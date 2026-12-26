import Cleap.Bridge.M30Bound

/-!
# Cleap.Bridge.M56Scale: each input row divided by its common divisor before the search (step M56, an experiment)

doc/TASK-LEAN-AFTER-692.md M56; doc/reports/REPORT-M56.md. A finder's work grows with the coefficients: step M30 divides each fact by every number up to its largest
coefficient. Here the rows are first divided by the greatest common divisor of their coefficients. The finder sees only the divided rows. What it finds is then turned into
evidence about the original ones, and nothing else is trusted. **No rule of the library and no table reads this module.**

* `primitive`, `scaled`: the divided rows, one for each original one. Rows without coefficients, with the divisor 1, or of another width stay as they are.
* `Translation n gs gs'`: how rows `gs'` follow from `gs`: lines of a step M23 derivation, and for each row of `gs'` the original row or the line that it is. It comes with
  proofs, so a wrong reference can't be written down. `translation`: the one for `scaled`.
* `Translation.lift_check`: **a derivation from the new rows becomes one from the original rows**, which step M23's check accepts. `Translation.back`: the same for replies.
* `findScaled`, `seekScaled`, `seekScaledValue`: step M30's finder on the divided rows, with replies about the original request.
* `opposite_clash`, `equation_clash`: an equation whose divisor doesn't divide its constant is excluded by two divisions and a sum, without a search. `equation_kept`: otherwise
  its two rows are still an equation.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M56Scale

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.AbsCases (lin2)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound (Reply Work Limits)

/-! ## One row -/

/-- The greatest common divisor, 0 where every number is 0. -/
def common : List Int → Nat
  | [] => 0
  | c :: cs => Nat.gcd c.natAbs (common cs)

theorem common_dvd : ∀ {cs : List Int}, ∀ c ∈ cs, common cs ∣ c.natAbs
  | _ :: _, _, .head _ => Nat.gcd_dvd_left _ _
  | _ :: _, c, .tail _ h => Nat.dvd_trans (Nat.gcd_dvd_right _ _) (common_dvd c h)

theorem common_emod {cs : List Int} {c : Int} (h : c ∈ cs) : c % (common cs : Int) = 0 :=
  Int.emod_eq_zero_of_dvd (Int.ofNat_dvd_left.mpr (common_dvd c h))

theorem common_mul (m : Nat) : ∀ cs : List Int, common (cs.map ((m : Int) * ·)) = m * common cs
  | [] => rfl
  | c :: cs => by
    show Nat.gcd ((m : Int) * c).natAbs (common (cs.map ((m : Int) * ·))) = m * Nat.gcd c.natAbs (common cs)
    rw [common_mul m cs, Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left]

theorem common_neg : ∀ cs : List Int, common (cs.map (-·)) = common cs
  | [] => rfl
  | c :: cs => by
    show Nat.gcd (-c).natAbs (common (cs.map (-·))) = Nat.gcd c.natAbs (common cs)
    rw [common_neg cs, Int.natAbs_neg]

/-- **When a row is divided**: it is over the `n` unknowns, and its coefficients have a common divisor above 1. -/
def divides (n : Nat) (c : Con) : Bool := decide (c.cs.length = n ∧ 2 ≤ common c.cs)

theorem divides_spec {n : Nat} {c : Con} (h : divides n c = true) : c.cs.length = n ∧ 2 ≤ common c.cs := of_decide_eq_true h

/-- The row divided by the common divisor of its coefficients, with the constant rounded up. -/
def primitive (n : Nat) (c : Con) : Con :=
  if divides n c then let r := divide (common c.cs) (c.cs, c.k); ⟨c.guard, r.1, r.2⟩ else c

/-- **The same solutions**, in natural numbers. -/
theorem primitive_iff (n : Nat) (c : Con) (y : List Nat) : (primitive n c).holds y = true ↔ c.holds y = true := by
  unfold primitive
  split
  · rename_i h
    have h := (divides_spec h).2
    have hd : ∀ a ∈ c.cs, (common c.cs : Int) ∣ a := fun a ha => Int.dvd_of_emod_eq_zero (common_emod ha)
    show decide (dot (c.cs.map (· / (common c.cs : Int))) y + ceil c.k (common c.cs) ≤ 0) = true ↔ decide (dot c.cs y + c.k ≤ 0) = true
    rw [decide_eq_true_iff, decide_eq_true_iff, Diff.dot_div y hd, div_iff (by omega)]
  · exact Iff.rfl

/-- **Nothing is left to divide**: the coefficients of a divided row have no common divisor above 1. -/
theorem primitive_done (n : Nat) (c : Con) : divides n (primitive n c) = false := by
  cases h : divides n c with
  | false => rw [show primitive n c = c from ite_eq_right (by rw [h]; exact Bool.false_ne_true), h]
  | true =>
    have hg := (divides_spec h).2
    rw [show primitive n c = _ from ite_eq_left h]
    refine decide_eq_false fun hh => ?_
    have h2 : 2 ≤ common (c.cs.map (· / (common c.cs : Int))) := hh.2
    have e : (c.cs.map (· / (common c.cs : Int))).map ((common c.cs : Int) * ·) = c.cs := by
      rw [List.map_map]
      exact (List.map_congr_left fun a ha => Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (common_emod ha))).trans (List.map_id'' (fun _ => rfl) c.cs)
    have := common_mul (common c.cs) (c.cs.map (· / (common c.cs : Int)))
    rw [e] at this
    have := Nat.eq_of_mul_eq_mul_left (by omega) (this.symm.trans (Nat.mul_one _).symm)
    omega

/-! ## All rows -/

/-- **What the finder sees.** Row `i` here is row `i` of the request, divided or not. -/
def scaled (n : Nat) (gs : List Con) : List Con := gs.map (primitive n)

theorem scaled_sol (n : Nat) (gs : List Con) (y : List Nat) : Sol (scaled n gs) y ↔ Sol gs y :=
  ⟨fun h c hc => (primitive_iff n c y).mp (h _ (List.mem_map_of_mem hc)), fun h c hc => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
    exact (primitive_iff n b y).mpr (h b hb)⟩

/-- How many rows change. -/
def changes (n : Nat) (gs : List Con) : Nat := (gs.filter (divides n)).length

/-- One line for each row that is divided. The first row has the number `i`. -/
def linesFrom (n : Nat) : (i : Nat) → List Con → List Line
  | _, [] => []
  | i, c :: gs => if divides n c then ⟨.div (common c.cs) (.row i), ((primitive n c).cs, (primitive n c).k)⟩ :: linesFrom n (i + 1) gs else linesFrom n (i + 1) gs

/-- Where each row is: a row of the request that stayed, or a line. `l` is the number of the next line. -/
def sourcesFrom (n : Nat) : (i l : Nat) → List Con → List Src
  | _, _, [] => []
  | i, l, c :: gs => if divides n c then .line l :: sourcesFrom n (i + 1) (l + 1) gs else .row i :: sourcesFrom n (i + 1) l gs

/-- **The rows of an equation come after the guards, and change nothing before them.** So the guards' lines are the same for every requested value. -/
theorem linesFrom_append (n : Nat) (ex : List Con) : ∀ (i : Nat) (gs : List Con), linesFrom n i (gs ++ ex) = linesFrom n i gs ++ linesFrom n (i + gs.length) ex
  | _, [] => rfl
  | i, c :: gs => by
    have ih := linesFrom_append n ex (i + 1) gs
    rw [show i + 1 + gs.length = i + (gs.length + 1) by omega] at ih
    show (if divides n c then _ :: linesFrom n (i + 1) (gs ++ ex) else linesFrom n (i + 1) (gs ++ ex)) =
      (if divides n c then _ :: linesFrom n (i + 1) gs else linesFrom n (i + 1) gs) ++ linesFrom n (i + (gs.length + 1)) ex
    rw [ih]
    split <;> rfl

/-! ## What the check does with more lines -/

variable {n : Nat} {gs gs' : List Con}

theorem find_more {ls more : List Line} {b b' : Nat} (hb : b ≤ b') {s : Src} {r : Row} (h : find n gs ls b s = .ok r) : find n gs (ls ++ more) b' s = .ok r := by
  cases s with
  | row i => exact h
  | unknown j => exact h
  | line i =>
    dsimp only [find] at h ⊢
    split at h
    · rename_i l hl
      split at h
      · rename_i hi
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hl).1, hl]
        dsimp only
        rw [ite_eq_left (Nat.lt_of_lt_of_le hi hb)]; exact h
      · cases h
    · cases h

/-- The same rule with other names for its sources. -/
def renameRule (f : Src → Src) : Rule → Rule
  | .sum ps => .sum (ps.map fun p => (p.1, f p.2))
  | .div d s => .div d (f s)

theorem total_rename {look look' : Src → Except Why Row} {f : Src → Src} (h : ∀ s r, look s = .ok r → look' (f s) = .ok r) :
    ∀ {ps : List (Int × Src)} {r : Row}, total n look ps = .ok r → total n look' (ps.map fun p => (p.1, f p.2)) = .ok r
  | [], _, e => e
  | (m, s) :: ps, r, e => by
    rw [List.map_cons]
    unfold total at e ⊢
    split at e
    · cases e
    · rename_i hm
      rw [ite_eq_right hm]
      split at e
      · rename_i a t ha ht
        dsimp only
        rw [h _ _ ha, total_rename h ht]; exact e
      · cases e
      · cases e

/-- **A rule gives the same row from the renamed sources.** -/
theorem derive_rename {look look' : Src → Except Why Row} {f : Src → Src} (h : ∀ s r, look s = .ok r → look' (f s) = .ok r) :
    ∀ {R : Rule} {r : Row}, derive n look R = .ok r → derive n look' (renameRule f R) = .ok r
  | .sum _, _, e => total_rename h e
  | .div d s, r, e => by
    show derive n look' (.div d (f s)) = .ok r
    dsimp only [derive] at e ⊢
    split at e
    · cases e
    · rename_i hd
      rw [ite_eq_right hd]
      split at e
      · cases e
      · rename_i a ha
        rw [h _ _ ha]; exact e

theorem wrong_of_derive {look : Src → Except Why Row} {l : Line} (h : derive n look l.how = .ok l.says) : wrong n look l = none := by
  unfold wrong; rw [h]; exact ite_eq_left rfl

theorem firstWrong_of {all : List Line} : ∀ {ls : List Line} {i : Nat}, (∀ (k : Nat) (l : Line), ls[k]? = some l → wrong n (find n gs all (i + k)) l = none) →
    firstWrong n gs all i ls = none
  | [], _, _ => rfl
  | l :: ls, i, h => by
    unfold firstWrong
    rw [show wrong n (find n gs all i) l = none from h 0 l rfl]
    exact firstWrong_of fun k l' e => by
      have := h (k + 1) l' e
      rwa [show i + (k + 1) = i + 1 + k by omega] at this

theorem firstWrong_append {all : List Line} : ∀ {ls more : List Line} {i : Nat}, firstWrong n gs all i ls = none → firstWrong n gs all (i + ls.length) more = none →
    firstWrong n gs all i (ls ++ more) = none
  | [], _, _, _, h => h
  | l :: ls, more, i, h, h' => by
    unfold firstWrong at h
    split at h
    · cases h
    · rename_i hl
      show (match wrong n (find n gs all i) l with | some w => some (Refused.line i w) | none => firstWrong n gs all (i + 1) (ls ++ more)) = none
      rw [hl]
      exact firstWrong_append h (by rwa [List.length_cons, show i + (ls.length + 1) = i + 1 + ls.length by omega] at h')

/-! ## Translations -/

/-- **How the rows `gs'` follow from the rows `gs`.** The proofs are part of it. -/
structure Translation (n : Nat) (gs gs' : List Con) where
  lines : List Line
  /-- For each row of `gs'`, what it is: a row of `gs` or a line. -/
  sources : List Src
  /-- Step M23's check accepts each line, from the rows `gs`. -/
  right : firstWrong n gs lines 0 lines = none
  /-- Each row of `gs'` is what its source says. -/
  names : ∀ (i : Nat) (r : Row), find n gs' [] 0 (.row i) = .ok r → ∃ s, sources[i]? = some s ∧ find n gs lines lines.length s = .ok r
  /-- Points can be taken over as they are. -/
  points : ∀ y : List Nat, Sol gs' y → Sol gs y

namespace Translation

variable (T : Translation n gs gs')

/-- A source in a derivation from the new rows, as one from the original rows. A row that isn't there keeps its number, and the check refuses it. -/
def source : Src → Src
  | .row i => (T.sources[i]?).getD (.row i)
  | .line i => .line (T.lines.length + i)
  | .unknown j => .unknown j

def line (l : Line) : Line := ⟨renameRule T.source l.how, l.says⟩

/-- **A derivation from the new rows as one from the original rows**: the lines of the translation, and then its own with the sources renamed. -/
def lift (D : Derivation) : Derivation := ⟨T.lines ++ D.lines.map T.line, T.source D.last⟩

theorem find_lift {ls : List Line} {b : Nat} {s : Src} {r : Row} (h : find n gs' ls b s = .ok r) :
    find n gs (T.lines ++ ls.map T.line) (T.lines.length + b) (T.source s) = .ok r := by
  cases s with
  | row i =>
    obtain ⟨s, hs, hr⟩ := T.names i r h
    show find n gs _ _ ((T.sources[i]?).getD (.row i)) = .ok r
    rw [hs]
    exact find_more (Nat.le_add_right _ _) hr
  | unknown j => exact h
  | line i =>
    dsimp only [find] at h
    show find n gs _ _ (.line (T.lines.length + i)) = .ok r
    dsimp only [find]
    split at h
    · rename_i l hl
      split at h
      · rename_i hi
        rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem?_map, hl]
        show (if T.lines.length + i < T.lines.length + b then _ else _) = _
        rw [ite_eq_left (Nat.add_lt_add_left hi _)]; exact h
      · cases h
    · cases h

/-- **What step M23's check accepts from the new rows, it accepts from the original ones**, after the translation. -/
theorem lift_check {D : Derivation} (h : check n gs' D = none) : check n gs (T.lift D) = none := by
  unfold check at h
  split at h
  · cases h
  · rename_i hl
    split at h
    · cases h
    · rename_i r hr
      have h1 : firstWrong n gs (T.lift D).lines 0 (T.lift D).lines = none := by
        refine firstWrong_append (firstWrong_of fun k l e => ?_) (firstWrong_of fun k l e => ?_)
        · have := wrong_none (firstWrong_none T.right k l e)
          have := derive_rename (f := id) (look' := find n gs (T.lift D).lines (0 + k)) (fun s r => find_more (Nat.le_refl _)) this
          refine wrong_of_derive ?_
          revert this
          cases l.how with
          | sum ps => intro this; rwa [show renameRule id (.sum ps) = .sum ps from congrArg Rule.sum (List.map_id'' (fun _ => rfl) ps)] at this
          | div d s => exact id
        · rw [List.getElem?_map] at e
          obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp e
          have := wrong_none (firstWrong_none hl k l' hl')
          rw [Nat.zero_add] at this ⊢
          exact wrong_of_derive (l := T.line l') (derive_rename (fun s r => T.find_lift) this)
      unfold check
      rw [h1]
      have hf := T.find_lift hr
      rw [show T.lines.length + D.lines.length = (T.lift D).lines.length by
        show _ = (T.lines ++ D.lines.map T.line).length; rw [List.length_append, List.length_map]] at hf
      show (match find n gs (T.lift D).lines (T.lift D).lines.length (T.source D.last) with | .error w => _ | .ok r => _) = none
      rw [show find n gs (T.lift D).lines (T.lift D).lines.length (T.source D.last) = .ok r from hf]
      exact h

/-- **A reply about the new rows as one about the original rows.** A stop stays a stop. -/
def back : Reply n gs' → Reply n gs
  | .excluded D ok => .excluded (T.lift D) (T.lift_check ok)
  | .point y length solves => .point y length (T.points y solves)
  | .stopped why => .stopped why

theorem back_excludes (r : Reply n gs') : (T.back r).excludes = r.excludes := by cases r <;> rfl

theorem back_solves (r : Reply n gs') : (T.back r).solves = r.solves := by cases r <;> rfl

end Translation

/-! ## The translation for the divided rows -/

theorem linesFrom_right {all : List Line} : ∀ {rest : List Con} {i b : Nat}, (∀ k c, rest[k]? = some c → gs[i + k]? = some c) →
    firstWrong n gs all b (linesFrom n i rest) = none
  | [], _, _, _ => rfl
  | c :: rest, i, b, h => by
    have ih : ∀ b, firstWrong n gs all b (linesFrom n (i + 1) rest) = none := fun b => linesFrom_right fun k c' e => by
      rw [show i + 1 + k = i + (k + 1) by omega]; exact h (k + 1) c' e
    unfold linesFrom
    split
    · rename_i hd
      obtain ⟨hl, hg⟩ := divides_spec hd
      unfold firstWrong
      have hf : find n gs all b (.row i) = .ok (c.cs, c.k) := by
        dsimp only [find]
        rw [show gs[i]? = some c from h 0 c rfl]
        exact ite_eq_left hl
      have hn : firstLeft (common c.cs) c.cs 0 = none := by
        have : ∀ (cs : List Int) (j : Nat), (∀ a ∈ cs, a % (common c.cs : Int) = 0) → firstLeft (common c.cs) cs j = none := by
          intro cs
          induction cs with
          | nil => intro _ _; rfl
          | cons a cs ih =>
            intro j ha
            unfold firstLeft
            rw [ite_eq_left (ha a (.head _))]
            exact ih _ fun a' h' => ha a' (.tail _ h')
        exact this _ _ fun a ha => common_emod ha
      rw [wrong_of_derive (l := ⟨.div (common c.cs) (.row i), ((primitive n c).cs, (primitive n c).k)⟩) (by
        dsimp only [derive]
        rw [ite_eq_right (by omega), hf]
        dsimp only
        rw [hn]
        unfold primitive
        rw [ite_eq_left hd])]
      exact ih _
    · exact ih _

theorem sourcesFrom_names {before : List Line} : ∀ {rest : List Con} {i : Nat} {more : List Line}, (∀ k c, rest[k]? = some c → gs[i + k]? = some c) →
    ∀ (k : Nat) (c : Con), rest[k]? = some c → c.cs.length = n → ∃ s, (sourcesFrom n i before.length rest)[k]? = some s ∧
      find n gs (before ++ linesFrom n i rest ++ more) (before ++ linesFrom n i rest ++ more).length s = .ok ((primitive n c).cs, (primitive n c).k)
  | [], _, _, _, _, _, e, _ => nomatch e
  | c :: rest, i, more, h, k, c', e, hw => by
    have h' : ∀ k c', rest[k]? = some c' → gs[i + 1 + k]? = some c' := fun k c' e => by
      rw [show i + 1 + k = i + (k + 1) by omega]; exact h (k + 1) c' e
    unfold sourcesFrom linesFrom
    split
    · rename_i hd
      cases k with
      | zero =>
        cases e
        refine ⟨_, rfl, ?_⟩
        dsimp only [find]
        rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        show (if before.length < _ then _ else _) = _
        exact ite_eq_left (by rw [List.length_append, List.length_append, List.length_cons]; omega)
      | succ k =>
        obtain ⟨s, h1, h2⟩ := sourcesFrom_names (before := before ++ [⟨.div (common c.cs) (.row i), ((primitive n c).cs, (primitive n c).k)⟩]) (more := more) h' k c' e hw
        rw [List.length_append] at h1
        rw [List.append_assoc before] at h2
        exact ⟨s, h1, h2⟩
    · rename_i hd
      cases k with
      | zero =>
        cases e
        refine ⟨_, rfl, ?_⟩
        dsimp only [find]
        rw [show gs[i]? = some c from h 0 c rfl]
        unfold primitive
        rw [ite_eq_right hd]
        exact ite_eq_left hw
      | succ k => exact sourcesFrom_names h' k c' e hw

theorem primitive_length (n : Nat) (c : Con) : (primitive n c).cs.length = c.cs.length := by
  unfold primitive; split
  · exact List.length_map ..
  · rfl

/-- **The divided rows from the original ones**, for any rows. -/
def translation (n : Nat) (gs : List Con) : Translation n gs (scaled n gs) where
  lines := linesFrom n 0 gs
  sources := sourcesFrom n 0 0 gs
  right := linesFrom_right fun k c e => by rwa [Nat.zero_add]
  names i r h := by
    dsimp only [find] at h
    split at h
    · rename_i c' hc
      split at h
      · rename_i hw
        cases h
        unfold scaled at hc
        rw [List.getElem?_map] at hc
        obtain ⟨c, hi, rfl⟩ := Option.map_eq_some_iff.mp hc
        have := sourcesFrom_names (gs := gs) (before := []) (more := []) (i := 0) (fun k c e => by rwa [Nat.zero_add]) i c hi ((primitive_length n c).symm.trans hw)
        rwa [List.append_nil] at this
      · cases h
    · cases h
  points y := (scaled_sol n gs y).mp

/-! ## The finder on the divided rows -/

/-- Without the lines that the end doesn't need, such as the divisions of rows that weren't used. The shorter derivation is checked again, and if it weren't accepted the longer one
would stay. -/
def tidy : Reply n gs → Reply n gs
  | .excluded D ok => if h : check n gs (M30Bound.pruned D) = none then .excluded (M30Bound.pruned D) h else .excluded D ok
  | r => r

theorem tidy_excludes (r : Reply n gs) : (tidy r).excludes = r.excludes := by
  cases r with
  | excluded D ok => unfold tidy; dsimp only; split <;> rfl
  | point | stopped => rfl

theorem tidy_solves (r : Reply n gs) : (tidy r).solves = r.solves := by
  cases r with
  | excluded D ok => unfold tidy; dsimp only; split <;> rfl
  | point | stopped => rfl

/-- **Step M30's finder on the divided rows.** The reply is about the rows `gs`. The work is that of the finder, without the translation. -/
def findScaled (lim : Limits) (n : Nat) (gs : List Con) : Reply n gs × Work :=
  let r := M30Bound.find lim n (scaled n gs)
  (tidy ((translation n gs).back r.1), r.2)

/-- **It answers exactly where the finder answers on the divided rows**: no exclusion and no point is lost on the way back. -/
theorem findScaled_same (lim : Limits) (n : Nat) (gs : List Con) :
    (findScaled lim n gs).1.excludes = (M30Bound.find lim n (scaled n gs)).1.excludes ∧ (findScaled lim n gs).1.solves = (M30Bound.find lim n (scaled n gs)).1.solves :=
  ⟨(tidy_excludes _).trans (Translation.back_excludes _ _), (tidy_solves _).trans (Translation.back_solves _ _)⟩

section Request

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {lim : Limits}

/-- For the guards of a request, and any value. -/
def seekScaled (lim : Limits) (ρ : Env Γ) (e : Tm Γ a) : Reply (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 × Work := findScaled lim _ _

/-- For one requested value. The rows of its equation are divided too, by their own divisor. -/
def seekScaledValue (lim : Limits) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : Reply (valueSystem ρ e v).1 (valueSystem ρ e v).2 × Work := findScaled lim _ _

/-- **An exclusion is one of the original term.** -/
theorem seekScaled_excl (h : (seekScaled lim ρ e).1.excludes = true) : Cleap.Bridge.AbsRules.Excl ρ e := fun _ hv hd =>
  let ⟨y, _, hy⟩ := system_sol (Under.zero ρ) hv hd
  Reply.unsolvable h y hy

theorem seekScaledValue_excl (h : (seekScaledValue lim ρ e v).1.excludes = true) (hv : Total v) : ¬ Derives ρ e v := fun hd =>
  let ⟨y, _, hy⟩ := valueSystem_sol hv hd
  Reply.unsolvable h y hy

/-- **A point is a result**, in the grammar of step M26. -/
theorem seekScaled_result (hg : Cleap.Bridge.M26Answer.Evaluable ρ e = true) (h : (seekScaled lim ρ e).1.solves = true) : ∃ v, Total v ∧ Derives ρ e v :=
  (Cleap.Bridge.M26Answer.result_iff_rows hg).mpr (Reply.solvable h)

end Request

/-! ## Equations -/

theorem opposite_sum : ∀ (cs : List Int) (z : List Int), z = List.replicate cs.length 0 → lin2 1 cs 1 (lin2 1 (cs.map (-·)) 1 z) = z
  | [], _, h => by cases h; rfl
  | c :: cs, _, h => by
    cases h
    show (1 * c + 1 * (1 * -c + 1 * 0)) :: lin2 1 cs 1 (lin2 1 (cs.map (-·)) 1 (List.replicate cs.length 0)) = 0 :: List.replicate cs.length 0
    rw [opposite_sum cs _ rfl]
    exact congrArg (· :: _) (by omega)

/-- A sum of the rows `i` and `j`, and nothing else. -/
def together (n i j : Nat) (k : Int) : Derivation := ⟨[⟨.sum [(1, .row i), (1, .row j)], (List.replicate n 0, k)⟩], .line 0⟩

/-- **Two rows with opposite coefficients whose constants add up to more than 0** exclude everything. -/
theorem opposite_clash {i j a b : Nat} {cs : List Int} {k k' : Int} (hi : gs[i]? = some ⟨a, cs, k⟩) (hj : gs[j]? = some ⟨b, cs.map (-·), k'⟩) (hl : cs.length = n)
    (hk : 0 < k + k') : check n gs (together n i j (k + k')) = none := by
  subst hl
  have h1 : derive cs.length (find cs.length gs (together cs.length i j (k + k')).lines 0) (.sum [(1, .row i), (1, .row j)]) = .ok (List.replicate cs.length 0, k + k') := by
    show total cs.length _ [(1, .row i), (1, .row j)] = _
    have e1 : find cs.length gs (together cs.length i j (k + k')).lines 0 (.row i) = .ok (cs, k) := by
      dsimp only [find]; rw [hi]; exact ite_eq_left rfl
    have e2 : find cs.length gs (together cs.length i j (k + k')).lines 0 (.row j) = .ok (cs.map (-·), k') := by
      dsimp only [find]; rw [hj]; exact ite_eq_left (List.length_map ..)
    unfold total total total
    rw [e1, e2]
    show Except.ok (plus 1 (cs, k) (plus 1 (cs.map (-·), k') (List.replicate cs.length 0, 0))) = _
    unfold plus
    dsimp only
    rw [opposite_sum cs _ rfl]
    rw [show 1 * k + (1 * k' + 0) = k + k' by omega]
  have h2 : firstWrong cs.length gs (together cs.length i j (k + k')).lines 0 (together cs.length i j (k + k')).lines = none := by
    show firstWrong cs.length gs _ 0 [_] = none
    unfold firstWrong
    rw [wrong_of_derive (l := ⟨.sum [(1, .row i), (1, .row j)], (List.replicate cs.length 0, k + k')⟩) h1]
    rfl
  unfold check
  rw [h2]
  show (ends (List.replicate cs.length 0, k + k')).map Refused.last = none
  have h3 : M15Sum.firstNeg (List.replicate cs.length (0 : Int)) 0 = none :=
    M15Sum.firstNeg_none.mpr fun c hc => by rw [List.eq_of_mem_replicate hc]; exact Int.le_refl 0
  unfold ends
  dsimp only
  rw [h3]
  dsimp only
  rw [ite_eq_left hk]; rfl

theorem ceil_opposite {g : Nat} (hg : 0 < g) (k : Int) : ceil k g + ceil (-k) g = if k % (g : Int) = 0 then 0 else 1 := by
  have hg : (0 : Int) < g := Int.natCast_pos.mpr hg
  unfold ceil Diff.ceilDiv
  rw [Int.neg_neg]
  split
  · rename_i h
    rw [Int.neg_ediv_of_dvd (Int.dvd_of_emod_eq_zero h)]; omega
  · rename_i h
    have h1 := Int.mul_ediv_add_emod k g
    have h2 := Int.emod_nonneg k (Int.ne_of_gt hg)
    have h3 := Int.emod_lt_of_pos k hg
    have e : -k / (g : Int) = -(k / g) - 1 := by
      refine ((Int.ediv_emod_unique (r := g - k % g) hg).mpr ⟨?_, by omega, by omega⟩).1
      rw [Int.mul_sub, Int.mul_neg]; omega
    rw [e]; omega

theorem opposite_divides (n a b : Nat) (cs : List Int) (k : Int) : divides n ⟨b, cs.map (-·), -k⟩ = divides n ⟨a, cs, k⟩ := by
  unfold divides
  dsimp only
  rw [common_neg, List.length_map]

/-- The two rows of a divided equation: the coefficients are opposite again. -/
theorem primitive_opposite {a b : Nat} {cs : List Int} {k : Int} (h : divides n ⟨a, cs, k⟩ = true) :
    primitive n ⟨a, cs, k⟩ = ⟨a, cs.map (· / (common cs : Int)), ceil k (common cs)⟩ ∧
    primitive n ⟨b, cs.map (-·), -k⟩ = ⟨b, (cs.map (· / (common cs : Int))).map (-·), ceil (-k) (common cs)⟩ := by
  refine ⟨ite_eq_left h, ?_⟩
  unfold primitive
  rw [ite_eq_left ((opposite_divides n a b cs k).trans h)]
  dsimp only [divide]
  rw [common_neg, List.map_map, List.map_map]
  exact congrArg (Con.mk b · _) (List.map_congr_left fun c hc => Int.neg_ediv_of_dvd (Int.dvd_of_emod_eq_zero (common_emod hc)))

/-- **An equation whose divisor divides its constant stays an equation**: `cs · y + k = 0` in two rows, and afterwards one is the negative of the other again. -/
theorem equation_kept {a b : Nat} {cs : List Int} {k : Int} (h : divides n ⟨a, cs, k⟩ = true) (hk : k % (common cs : Int) = 0) :
    (primitive n ⟨b, cs.map (-·), -k⟩).cs = (primitive n ⟨a, cs, k⟩).cs.map (-·) ∧ (primitive n ⟨b, cs.map (-·), -k⟩).k = -(primitive n ⟨a, cs, k⟩).k := by
  obtain ⟨h1, h2⟩ := primitive_opposite (b := b) h
  rw [h1, h2]
  refine ⟨rfl, ?_⟩
  have := ceil_opposite (Nat.lt_of_lt_of_le Nat.two_pos (divides_spec h).2) k
  rw [ite_eq_left hk] at this
  show ceil (-k) _ = -ceil k _
  dsimp only at this; omega

/-- **One whose divisor doesn't divide it has no solution**, and here is the derivation from the original rows: the lines of the translation and one sum. No search is needed. -/
theorem equation_clash {i j a b : Nat} {cs : List Int} {k : Int} (hi : gs[i]? = some ⟨a, cs, k⟩) (hj : gs[j]? = some ⟨b, cs.map (-·), -k⟩)
    (h : divides n ⟨a, cs, k⟩ = true) (hk : k % (common cs : Int) ≠ 0) : check n gs ((translation n gs).lift (together n i j 1)) = none := by
  obtain ⟨h1, h2⟩ := primitive_opposite (b := b) h
  have hc := ceil_opposite (Nat.lt_of_lt_of_le Nat.two_pos (divides_spec h).2) k
  rw [ite_eq_right hk] at hc
  refine (translation n gs).lift_check ?_
  have := opposite_clash (n := n) (gs := scaled n gs) (i := i) (j := j) (by unfold scaled; rw [List.getElem?_map, hi]; exact congrArg some h1)
    (by unfold scaled; rw [List.getElem?_map, hj]; exact congrArg some h2) ((List.length_map ..).trans (divides_spec h).1) (by dsimp only at hc; omega)
  dsimp only at hc
  rwa [hc] at this

/-! ## The equation of a requested value -/

theorem common_of_unit {cs : List Int} {c : Int} (hc : c ∈ cs) (h : c.natAbs = 1) : common cs = 1 := Nat.dvd_one.mp (h ▸ common_dvd c hc)

theorem common_zeros : ∀ {cs : List Int}, (∀ c ∈ cs, c = 0) → common cs = 0
  | [], _ => rfl
  | c :: cs, h => by
    have h := List.forall_mem_cons.mp h
    show Nat.gcd c.natAbs (common cs) = 0
    rw [h.1, common_zeros h.2]; rfl

/-- A difference has a coefficient 1 or -1, or none at all. -/
theorem ends_unit : ∀ {cs : List Int} {i : Nat} {p : Nat × Nat}, Diff.ends i cs = some p → (∃ c ∈ cs, c.natAbs = 1) ∨ ∀ c ∈ cs, c = 0
  | [], _, _, _ => .inr nofun
  | c :: cs, i, p, h => by
    unfold Diff.ends at h
    split at h
    · cases h
    · rename_i a b hr
      split at h
      · rename_i hc
        exact (ends_unit hr).imp (fun ⟨d, hd, h⟩ => ⟨d, .tail _ hd, h⟩) fun h => List.forall_mem_cons.mpr ⟨hc, h⟩
      · split at h
        · rename_i hc; exact .inl ⟨c, .head _, by rw [hc.1]; rfl⟩
        · split at h
          · rename_i hc; exact .inl ⟨c, .head _, by rw [hc.1]; rfl⟩
          · cases h

/-- A difference is never divided. -/
theorem primitive_edge {c : Con} (h : (Diff.edge? c).isSome = true) : primitive n c = c := by
  refine ite_eq_right fun hd => ?_
  have hg := (divides_spec hd).2
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨q, hq, -⟩ := Option.map_eq_some_iff.mp hp
  rcases ends_unit hq with ⟨a, ha, h1⟩ | h0
  · rw [common_of_unit ha h1] at hg; omega
  · rw [common_zeros h0] at hg; omega

section Value

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a}

/-- **The equation of a requested value isn't changed**, since step M9 has only differences there. So the rows of the finder are the divided guards, and the equation as the
request has it. -/
theorem scaled_value : scaled (valueSystem ρ e v).1 (valueSystem ρ e v).2 =
    scaled (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 ++ valueCons ρ e v := by
  show ((system (numIx ρ) 0 e).2 ++ valueCons ρ e v).map (primitive _) = _
  rw [List.map_append]
  refine congrArg (scaled _ _ ++ ·) ?_
  unfold valueCons
  split
  · rename_i cs k m _ _
    split
    · rename_i h
      have h1 : primitive (valueSystem ρ e v).1 ⟨0, cs, k - m⟩ = ⟨0, cs, k - m⟩ := primitive_edge h
      have h2 : primitive (valueSystem ρ e v).1 ⟨0, cs.map (-·), m - k⟩ = ⟨0, cs.map (-·), m - k⟩ := by
        refine ite_eq_right fun hd => ?_
        have he : m - k = -(k - m) := by omega
        rw [he, opposite_divides _ 0 0 cs (k - m)] at hd
        have hg := (divides_spec hd).2
        obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h
        obtain ⟨q, hq, -⟩ := Option.map_eq_some_iff.mp hp
        rcases ends_unit hq with ⟨a, ha, h1⟩ | h0
        · have hg : 2 ≤ common cs := hg
          rw [common_of_unit ha h1] at hg; omega
        · have hg : 2 ≤ common cs := hg
          rw [common_zeros h0] at hg; omega
      show [_, _] = _
      rw [h1, h2]
    · rfl
  · rfl

/-- **The equation in full**, also where it isn't a difference, such as `2a + 1 = 4`. Step M9 leaves such an equation out. -/
def fullCons (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : List Con := match equation (numIx ρ) 0 e, v.num? with
  | some (cs, k), some m => [⟨0, cs, k - m⟩, ⟨0, cs.map (-·), -(k - m)⟩]
  | _, _ => []

def fullSystem (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : Nat × List Con := let s := system (numIx ρ) 0 e; (s.1, s.2 ++ fullCons ρ e v)

theorem fullSystem_sol (hv : Total v) (hd : Derives ρ e v) : ∃ y : List Nat, y.length = (fullSystem ρ e v).1 ∧ Sol (fullSystem ρ e v).2 y := by
  unfold fullSystem fullCons
  split
  · rename_i cs k m he hm
    obtain ⟨y, m', h1, h2, -, h4, h5⟩ := equation_sol (Under.zero ρ) hv hd he
    rw [hm] at h4; cases h4
    refine ⟨y, h1, List.forall_mem_append.mpr ⟨h2, List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_, nofun⟩⟩⟩⟩
    · exact decide_eq_true (by show dot cs y + (k - m) ≤ 0; omega)
    · exact decide_eq_true (by show dot (cs.map (-·)) y + -(k - m) ≤ 0; rw [dot_neg]; omega)
  · obtain ⟨y, hl, hy⟩ := system_sol (Under.zero ρ) hv hd
    exact ⟨y, hl, by simpa only [List.append_nil] using hy⟩

/-- The finder on the guards and the full equation, all divided. -/
def seekFull (lim : Limits) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : Reply (fullSystem ρ e v).1 (fullSystem ρ e v).2 × Work := findScaled lim _ _

theorem seekFull_excl {lim : Limits} (h : (seekFull lim ρ e v).1.excludes = true) (hv : Total v) : ¬ Derives ρ e v := fun hd =>
  let ⟨y, _, hy⟩ := fullSystem_sol hv hd
  Reply.unsolvable h y hy

end Value

end Cleap.Bridge.M56Scale
