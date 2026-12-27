import Cleap.Bridge.M98Source

/-!
# Cleap.Bridge.M108Support: the guards that a contradiction rests on, and a replay with all others replaced (step M108, an experiment)

doc/TASK-LEAN-AFTER-928.md M108; doc/reports/REPORT-M108.md. Step M98 finds the part of the term behind each row that a derivation names. Here the parts become a support: numbers of guards, and
apart from them whether the equation of the requested value is used.

* `trim`: rows added with the multiplier 0 say nothing. Without them a derivation stays accepted (`trim_check`), and it names fewer rows.
* `support`: the numbers of the named guards in their order, each once, and the flag for the value's equation.
* `replace`: every guard outside the support becomes any other guard. The numbers of the guards stay. The numbers of the rows can change, as an equation has two rows and an inequality has one, so
  `follow` moves the derivation by its origins.
* `replace_guards`, `replace_value`: **the moved derivation is accepted for the new term**, with the same claim: every value, or the one value.
* `replace_support`: and it has the same support.

**A support is enough for this contradiction. It needn't be the only one, nor the smallest.** No rule or table reads this module. `#logic_neg_find` uses `trim` (step LU4).
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M108Support

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx ixs sumView? afterLead)
open Cleap.Bridge.AbsCases (lin2 unit)
open Cleap.Bridge.AbsRules (Atom leadAtoms)
open Cleap.Bridge.NegTable (Table)
open Cleap.Bridge.ValRule (libXV)
open Cleap.Bridge.M19Cert
open Cleap.Bridge.M23Round
open Cleap.Bridge.M88Plan (named ruleRows rowOf distinct mem_distinct)
open Cleap.Bridge.M98Source

/-! ## Rows added with the multiplier 0 -/

/-- A sum without the parts that are taken 0 times. -/
def trimRule : Rule → Rule
  | .sum ps => .sum (ps.filter fun p => p.1 ≠ 0)
  | .div d s => .div d s

def trim (D : Derivation) : Derivation := { D with lines := D.lines.map fun l => { l with how := trimRule l.how } }

section Rows

variable {n : Nat} {gs gs' : List Con} {D : Derivation}

/-- Lines that say the same are found alike. -/
theorem find_says {f : Line → Line} (hf : ∀ l, (f l).says = l.says) {ls : List Line} {b : Nat} {s : Src} : find n gs (ls.map f) b s = find n gs ls b s := by
  cases s with
  | row _ | unknown _ => rfl
  | line i =>
    dsimp only [find]
    rw [List.getElem?_map]
    cases ls[i]? with
    | none => rfl
    | some l => dsimp only [Option.map_some]; rw [hf]

theorem plus_zero {r t : Row} (hr : r.1.length = n) (ht : t.1.length = n) : plus 0 r t = t := by
  obtain ⟨rs, k⟩ := r
  obtain ⟨ts, m⟩ := t
  have : ∀ {rs ts : List Int}, rs.length = ts.length → lin2 0 rs 1 ts = ts := by
    intro rs
    induction rs with
    | nil => intro ts h; cases ts with | nil => rfl | cons _ _ => cases h
    | cons c cs ih =>
      intro ts h
      cases ts with
      | nil => cases h
      | cons t ts =>
        have := ih (Nat.succ.inj h)
        unfold lin2 at this ⊢
        rw [List.zipWith_cons_cons, this, Int.zero_mul, Int.zero_add, Int.one_mul]
  unfold plus
  rw [this (hr.trans ht.symm), Int.zero_mul, Int.zero_add]

theorem total_width {look : Src → Except Why Row} (h : ∀ s r, look s = .ok r → r.1.length = n) : ∀ {ps : List (Int × Src)} {r : Row}, total n look ps = .ok r → r.1.length = n
  | [], _, e => by cases e; exact List.length_replicate
  | (m, s) :: ps, r, e => by
    dsimp only [total] at e
    split at e
    · cases e
    · split at e
      · rename_i r' t hr ht
        cases e
        exact plus_length (h _ _ hr) (total_width h ht)
      · cases e
      · cases e

theorem derive_width {look : Src → Except Why Row} (h : ∀ s r, look s = .ok r → r.1.length = n) : ∀ {R : Rule} {r : Row}, derive n look R = .ok r → r.1.length = n
  | .sum _, _, e => total_width h e
  | .div d s, r, e => by
    dsimp only [derive] at e
    split at e
    · cases e
    · split at e
      · cases e
      · rename_i r' hr
        split at e
        · cases e
        · cases e
          exact List.length_map _ |>.trans (h _ _ hr)

/-- Every row that is found has a coefficient for each unknown, if the lines before have. -/
theorem find_width {ls : List Line} {b : Nat} (h : ∀ (i : Nat) (l : Line), i < b → ls[i]? = some l → l.says.1.length = n) (s : Src) (r : Row)
    (e : find n gs ls b s = .ok r) : r.1.length = n := by
  cases s with
  | row i =>
    dsimp only [find] at e
    split at e
    · split at e
      · rename_i hl; cases e; exact hl
      · cases e
    · cases e
  | line i =>
    dsimp only [find] at e
    split at e
    · rename_i l hl
      split at e
      · rename_i hi; cases e; exact h i l hi hl
      · cases e
    · cases e
  | unknown j =>
    dsimp only [find] at e
    split at e
    · cases e; exact unit_length ..
    · cases e

theorem lines_width {ls : List Line} (h : firstWrong n gs ls 0 ls = none) : ∀ (b i : Nat) (l : Line), i < b → ls[i]? = some l → l.says.1.length = n
  | 0, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | b + 1, i, l, hi, e => by
    have hl := wrong_none (firstWrong_none h i l e)
    rw [Nat.zero_add] at hl
    exact derive_width (find_width fun j l' hj e' => lines_width h b j l' (Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ hi)) e') hl

theorem total_trim {look : Src → Except Why Row} (h : ∀ s r, look s = .ok r → r.1.length = n) : ∀ {ps : List (Int × Src)} {r : Row}, total n look ps = .ok r →
    total n look (ps.filter fun p => p.1 ≠ 0) = .ok r
  | [], _, e => e
  | (m, s) :: ps, r, e => by
    dsimp only [total] at e
    split at e
    · cases e
    · rename_i hm
      split at e
      · rename_i r' t hr ht
        cases e
        have ih := total_trim h ht
        by_cases h0 : m = 0
        · subst h0
          rw [List.filter_cons_of_neg (by simp), ih, plus_zero (h _ _ hr) (total_width h ht)]
        · rw [List.filter_cons_of_pos (by simp [h0])]
          dsimp only [total]
          rw [ite_eq_right hm, hr, ih]
      · cases e
      · cases e

theorem derive_trim {look : Src → Except Why Row} (h : ∀ s r, look s = .ok r → r.1.length = n) {R : Rule} {r : Row} (e : derive n look R = .ok r) :
    derive n look (trimRule R) = .ok r := by
  cases R with
  | sum _ => exact total_trim h e
  | div _ _ => exact e

/-- One line that follows. -/
theorem wrong_of {look : Src → Except Why Row} {l : Line} (h : derive n look l.how = .ok l.says) : wrong n look l = none := by
  unfold wrong
  rw [h]
  exact ite_eq_left rfl

/-- **Lines changed one by one**: if each still follows, all do. -/
theorem firstWrong_map {f : Line → Line} {all all' : List Line} : ∀ {ls : List Line} {i : Nat},
    (∀ k l, ls[k]? = some l → wrong n (find n gs' all' (i + k)) (f l) = none) → firstWrong n gs' all' i (ls.map f) = none
  | [], _, _ => rfl
  | l :: ls, i, h => by
    unfold firstWrong
    rw [List.map_cons]
    dsimp only
    have h0 := h 0 l rfl
    rw [Nat.add_zero] at h0
    rw [h0]
    exact firstWrong_map (all := all) fun k l' e => by
      have := h (k + 1) l' e
      rwa [Nat.add_right_comm, Nat.add_assoc]

/-- The parts of an accepted derivation. -/
theorem check_none : check n gs D = none ↔ firstWrong n gs D.lines 0 D.lines = none ∧ ∃ r, find n gs D.lines D.lines.length D.last = .ok r ∧ ends r = none := by
  unfold check
  cases firstWrong n gs D.lines 0 D.lines with
  | some _ => exact ⟨nofun, fun h => nomatch h.1⟩
  | none =>
    cases find n gs D.lines D.lines.length D.last with
    | error _ => exact ⟨nofun, fun ⟨_, _, h, _⟩ => nomatch h⟩
    | ok r => exact ⟨fun h => ⟨rfl, r, rfl, Option.map_eq_none_iff.mp h⟩, fun ⟨_, _, h, h'⟩ => by cases h; exact Option.map_eq_none_iff.mpr h'⟩

/-- **A derivation stays accepted without them.** -/
theorem trim_check (h : check n gs D = none) : check n gs (trim D) = none := by
  obtain ⟨hf, r, hr, he⟩ := check_none.mp h
  refine check_none.mpr ⟨firstWrong_map (all := D.lines) fun k l e => ?_, r, ?_, he⟩
  · have hl := wrong_none (firstWrong_none hf k l e)
    refine wrong_of ?_
    have : find n gs (D.lines.map fun l => { l with how := trimRule l.how }) (0 + k) = find n gs D.lines (0 + k) := funext fun _ => find_says (f := fun l => { l with how := trimRule l.how }) fun _ => rfl
    show derive n (find n gs (D.lines.map _) (0 + k)) (trimRule l.how) = _
    rw [this]
    exact derive_trim (find_width fun i l' _ e' => lines_width hf (i + 1) i l' (Nat.lt_succ_self i) e') hl
  · show find n gs (D.lines.map _) (D.lines.map _).length D.last = _
    rw [List.length_map, find_says (f := fun l => { l with how := trimRule l.how }) fun _ => rfl]
    exact hr

/-! ## Rows with other numbers -/

def moveSrc (f : Nat → Nat) : Src → Src
  | .row i => .row (f i)
  | s => s

def moveRule (f : Nat → Nat) : Rule → Rule
  | .sum ps => .sum (ps.map fun p => (p.1, moveSrc f p.2))
  | .div d s => .div d (moveSrc f s)

/-- The derivation with a new number for each row of the request. What the lines say stays. -/
def move (f : Nat → Nat) (D : Derivation) : Derivation := ⟨D.lines.map fun l => { l with how := moveRule f l.how }, moveSrc f D.last⟩

variable {f : Nat → Nat}

theorem find_move {ls : List Line} {b : Nat} {s : Src} {r : Row} (hs : ∀ i ∈ rowOf s, ∀ c, gs[i]? = some c → gs'[f i]? = some c) (h : find n gs ls b s = .ok r) :
    find n gs' (ls.map fun l => { l with how := moveRule f l.how }) b (moveSrc f s) = .ok r := by
  rw [find_says (f := fun l => { l with how := moveRule f l.how }) fun _ => rfl]
  cases s with
  | line _ | unknown _ => exact h
  | row i =>
    dsimp only [find, moveSrc] at h ⊢
    cases hc : gs[i]? with
    | none => rw [hc] at h; cases h
    | some c =>
      rw [hc] at h
      rw [hs i (.head _) c hc]
      dsimp only at h ⊢
      split at h
      · rename_i hl; rw [ite_eq_left hl]; exact h
      · cases h

theorem total_move {look look' : Src → Except Why Row} : ∀ {ps : List (Int × Src)} {r : Row}, (∀ p ∈ ps, ∀ r, look p.2 = .ok r → look' (moveSrc f p.2) = .ok r) →
    total n look ps = .ok r → total n look' (ps.map fun p => (p.1, moveSrc f p.2)) = .ok r
  | [], _, _, e => e
  | (m, s) :: ps, r, h, e => by
    dsimp only [total] at e
    split at e
    · cases e
    · rename_i hm
      split at e
      · rename_i r' t hr ht
        cases e
        rw [List.map_cons]
        dsimp only [total]
        rw [ite_eq_right hm, h _ (.head _) _ hr, total_move (fun p hp => h p (.tail _ hp)) ht]
      · cases e
      · cases e

theorem derive_move {look look' : Src → Except Why Row} : ∀ {R : Rule} {r : Row}, (∀ s, (∀ i ∈ rowOf s, i ∈ ruleRows R) → ∀ r, look s = .ok r → look' (moveSrc f s) = .ok r) →
    derive n look R = .ok r → derive n look' (moveRule f R) = .ok r
  | .sum ps, _, h, e => total_move (fun p hp r hr => h p.2 (fun i hi => List.mem_flatMap.mpr ⟨p, hp, hi⟩) r hr) e
  | .div d s, r, h, e => by
    dsimp only [derive, moveRule] at e ⊢
    split at e
    · cases e
    · rename_i hd
      rw [ite_eq_right hd]
      split at e
      · cases e
      · rename_i r' hr
        rw [h s (fun _ hi => hi) _ hr]
        exact e

/-- **A derivation follows its rows**: it is accepted where each named row is there under its new number. The other rows can be anything. -/
theorem move_check (h : check n gs D = none) (hs : ∀ i ∈ named D, ∀ c, gs[i]? = some c → gs'[f i]? = some c) : check n gs' (move f D) = none := by
  obtain ⟨hf, r, hr, he⟩ := check_none.mp h
  refine check_none.mpr ⟨firstWrong_map (all := D.lines) fun k l e => wrong_of ?_, r, ?_, he⟩
  · refine derive_move (fun s hi r hr => find_move (fun i hm => hs i ?_) hr) (wrong_none (firstWrong_none hf k l e))
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, List.mem_of_getElem? e, hi i hm⟩)
  · show find n gs' (D.lines.map _) (D.lines.map _).length (moveSrc f D.last) = _
    rw [List.length_map]
    exact find_move (fun i hm => hs i (List.mem_append_right _ hm)) hr

theorem named_move : named (move f D) = (named D).map f := by
  have hs : ∀ s, rowOf (moveSrc f s) = (rowOf s).map f := fun s => by cases s <;> rfl
  have hR : ∀ R, ruleRows (moveRule f R) = (ruleRows R).map f := fun R => by
    cases R with
    | div _ s => exact hs s
    | sum ps =>
      show (ps.map _).flatMap _ = (ps.flatMap _).map f
      rw [List.flatMap_map, List.map_flatMap]
      exact congrArg (List.flatMap · ps) (funext fun p => hs p.2)
  unfold named move
  rw [List.map_append, hs, List.flatMap_map, List.map_flatMap]
  exact congrArg (· ++ _) (congrArg (List.flatMap · D.lines) (funext fun l => hR l.how))

/-- The rows of an accepted derivation are there. -/
theorem named_there (h : check n gs D = none) : ∀ i ∈ named D, ∃ c, gs[i]? = some c := by
  have hs : ∀ {ls : List Line} {b : Nat} {s : Src} {r : Row}, find n gs ls b s = .ok r → ∀ i ∈ rowOf s, ∃ c, gs[i]? = some c := by
    intro ls b s r e i hi
    cases s with
    | line _ | unknown _ => cases hi
    | row j =>
      cases hi with
      | tail _ hi => cases hi
      | head =>
        dsimp only [find] at e
        cases hc : gs[i]? with
        | none => rw [hc] at e; cases e
        | some c => exact ⟨c, rfl⟩
  have ht : ∀ {look : Src → Except Why Row} {ps : List (Int × Src)} {r : Row}, total n look ps = .ok r → ∀ p ∈ ps, ∃ r, look p.2 = .ok r := by
    intro look ps
    induction ps with
    | nil => exact fun _ _ hp => nomatch hp
    | cons q ps ih =>
      intro r e p hp
      dsimp only [total] at e
      split at e
      · cases e
      · split at e
        · rename_i r' t hr ht
          cases hp with
          | head => exact ⟨r', hr⟩
          | tail _ hp => exact ih ht p hp
        · cases e
        · cases e
  obtain ⟨hf, r, hr, -⟩ := check_none.mp h
  intro i hi
  rcases List.mem_append.mp hi with hi | hi
  · obtain ⟨l, hl, hi⟩ := List.mem_flatMap.mp hi
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hl
    have e := wrong_none (firstWrong_none hf k l hk)
    cases hR : l.how with
    | sum ps =>
      rw [hR] at e hi
      obtain ⟨p, hp, hi⟩ := List.mem_flatMap.mp hi
      obtain ⟨_, e⟩ := ht e p hp
      exact hs e i hi
    | div d s =>
      rw [hR] at e hi
      dsimp only [derive] at e
      split at e
      · cases e
      · split at e
        · cases e
        · rename_i hr; exact hs hr i hi
  · exact hs hr i hi

end Rows

/-! ## The support -/

/-- **What a contradiction rests on**: the numbers of the guards from 0, and whether the equation of the requested value is used. -/
structure Support where
  guards : List Nat
  value : Bool
  deriving DecidableEq, Repr

/-- A number put into its place in a rising list. -/
def put (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x = y then y :: ys else y :: put x ys

theorem mem_put {x z : Nat} : ∀ {ys : List Nat}, z ∈ put x ys ↔ z = x ∨ z ∈ ys
  | [] => List.mem_singleton.trans ⟨.inl, fun h => h.elim id nofun⟩
  | y :: ys => by
    unfold put
    split
    · exact List.mem_cons
    · split
      · rename_i e; subst e
        exact ⟨.inr, fun h => h.elim (fun e => e ▸ .head _) id⟩
      · rw [List.mem_cons, mem_put, List.mem_cons]
        exact ⟨fun h => h.elim (.inr ∘ .inl) (Or.imp_right .inr), fun h => h.elim (.inr ∘ .inl) (Or.imp_right .inr)⟩

/-- The parts of a list of origins. -/
def gather : List Origin → Support
  | [] => ⟨[], false⟩
  | .guard g _ :: os => { gather os with guards := put g (gather os).guards }
  | .result _ :: os => { gather os with value := true }

/-- An origin that a support has. -/
def Support.has (S : Support) : Origin → Bool
  | .guard g _ => decide (g ∈ S.guards)
  | .result _ => S.value

theorem gather_has : ∀ {os : List Origin} {o : Origin}, o ∈ os → (gather os).has o = true
  | .guard g s :: os, o, h => by
    cases h with
    | head => exact decide_eq_true (mem_put.mpr (.inl rfl))
    | tail _ h =>
      have := gather_has h
      cases o with
      | guard _ _ => exact decide_eq_true (mem_put.mpr (.inr (of_decide_eq_true this)))
      | result _ => exact this
  | .result _ :: os, o, h => by
    cases h with
    | head => rfl
    | tail _ h =>
      have := gather_has h
      cases o with
      | guard _ _ => exact this
      | result _ => rfl

/-- And a support has nothing else. -/
theorem gather_from : ∀ {os : List Origin}, (∀ g ∈ (gather os).guards, ∃ s, .guard g s ∈ os) ∧ ((gather os).value = true → ∃ s, .result s ∈ os)
  | [] => ⟨nofun, nofun⟩
  | .guard g s :: os => by
    have ⟨h1, h2⟩ := gather_from (os := os)
    refine ⟨fun g' h => ?_, fun h => let ⟨s, h⟩ := h2 h; ⟨s, .tail _ h⟩⟩
    rcases mem_put.mp h with rfl | h
    · exact ⟨s, .head _⟩
    · exact let ⟨s, h⟩ := h1 g' h; ⟨s, .tail _ h⟩
  | .result s :: os => by
    have ⟨h1, _⟩ := gather_from (os := os)
    exact ⟨fun g' h => let ⟨s, h⟩ := h1 g' h; ⟨s, .tail _ h⟩, fun _ => ⟨s, .head _⟩⟩

theorem put_rises {x : Nat} : ∀ {ys : List Nat}, ys.Pairwise (· < ·) → (put x ys).Pairwise (· < ·)
  | [], _ => .cons nofun .nil
  | y :: ys, h => by
    cases h with
    | cons h1 h2 =>
      unfold put
      split
      · rename_i hx
        refine .cons (fun z hz => ?_) (.cons h1 h2)
        cases hz with
        | head => exact hx
        | tail _ hz => exact Nat.lt_trans hx (h1 z hz)
      · split
        · exact .cons h1 h2
        · rename_i hx he
          refine .cons (fun z hz => ?_) (put_rises h2)
          rcases mem_put.mp hz with rfl | hz
          · omega
          · exact h1 z hz

/-- Its numbers rise, so each guard is there once. -/
theorem gather_rises : ∀ {os : List Origin}, (gather os).guards.Pairwise (· < ·)
  | [] => .nil
  | .guard _ _ :: os => put_rises (gather_rises (os := os))
  | .result _ :: os => gather_rises (os := os)

/-- **The support of a derivation**, from the origins of the request's rows. -/
def support (os : List Origin) (D : Derivation) : Support := gather ((named D).filterMap (os[·]?))

/-- **Without the parts that are taken 0 times the support is the same or smaller.** -/
theorem trim_support {os : List Origin} {D : Derivation} : (∀ g ∈ (support os (trim D)).guards, g ∈ (support os D).guards) ∧
    ((support os (trim D)).value = true → (support os D).value = true) := by
  have hn : ∀ i ∈ named (trim D), i ∈ named D := by
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨l', hl', hi⟩ := List.mem_flatMap.mp hi
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
      refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, hl, ?_⟩)
      dsimp only at hi
      cases hR : l.how with
      | div _ _ => rw [hR] at hi; exact hi
      | sum ps =>
        rw [hR] at hi
        obtain ⟨p, hp, hi⟩ := List.mem_flatMap.mp hi
        exact List.mem_flatMap.mpr ⟨p, (List.mem_filter.mp hp).1, hi⟩
    · exact List.mem_append_right _ hi
  have ho : ∀ o ∈ (named (trim D)).filterMap (os[·]?), (support os D).has o = true := fun o h =>
    let ⟨i, hi, e⟩ := List.mem_filterMap.mp h
    gather_has (List.mem_filterMap.mpr ⟨i, hn i hi, e⟩)
  exact ⟨fun g hg => let ⟨_, h⟩ := gather_from.1 g hg; of_decide_eq_true (ho _ h), fun hv => let ⟨_, h⟩ := gather_from.2 hv; ho _ h⟩

/-! ## Guards replaced -/

/-- What stands in the place of a guard, for each number. -/
abbrev Other : Type := (Δ : Ctx) → Nat → Atom Δ

/-- The leading guards from number `g` on. What isn't kept becomes the other guard. -/
def swap (keep : Nat → Bool) (w : Other) : Nat → {Δ : Ctx} → {c : Ty} → Tm Δ c → Tm Δ c
  | g, Δ, _, .guard (.atom rel ts k) e =>
    let a := if keep g then ⟨rel, ts, k⟩ else w Δ g
    .guard (.atom a.rel a.ts a.k) (swap keep w (g + 1) e)
  | _, _, _, e => e

/-- **The term with every other guard replaced.** Its private unknowns, the number of its guards and what stands after them stay. -/
def replace (keep : Nat → Bool) (w : Other) : {Δ : Ctx} → {c : Ty} → Tm Δ c → Tm Δ c
  | _, _, .let_ (a := .nat) .free body => .let_ .free (replace keep w body)
  | _, _, e => swap keep w 0 e

section Terms

variable {keep : Nat → Bool} {w : Other}

theorem swap_atoms {Δ : Ctx} {c : Ty} {g : Nat} {e : Tm Δ c} : ∀ {i : Nat}, (leadAtoms (swap keep w g e))[i]? = (leadAtoms e)[i]?.map fun a => if keep (g + i) then a else w Δ (g + i) := by
  fun_induction swap keep w g e with
  | case1 g Δ c rel ts k e a ih =>
    intro i
    cases i with
    | zero => rfl
    | succ i =>
      show (leadAtoms (swap keep w (g + 1) e))[i]? = _
      rw [ih, Nat.add_right_comm, Nat.add_assoc]; rfl
  | case2 g Δ c e hne =>
    intro i
    have : leadAtoms e = [] := by
      unfold leadAtoms
      split
      · exact (hne _ _ _ _ rfl).elim
      · rfl
    rw [this]; rfl

theorem swap_after {Δ : Ctx} {c : Ty} {g : Nat} {e : Tm Δ c} : afterLead (swap keep w g e) = afterLead e := by
  fun_induction swap keep w g e with
  | case1 _ _ _ _ _ _ _ _ ih => exact ih
  | case2 => rfl

/-- A term that doesn't begin with a private number doesn't afterwards. -/
theorem swap_not {Δ : Ctx} {c : Ty} {g : Nat} {e : Tm Δ c} (h : ∀ body, e = .let_ (a := .nat) .free body → False) : ∀ body, swap keep w g e = .let_ (a := .nat) .free body → False := by
  fun_induction swap keep w g e with
  | case1 => exact fun _ => nofun
  | case2 => exact h

theorem replace_count {pub : Nat → Int} {n : Nat} {Δ : Ctx} {c : Ty} {e : Tm Δ c} : (system pub n (replace keep w e)).1 = (system pub n e).1 := by
  fun_induction system pub n e with
  | case1 _ _ _ _ ih => exact ih
  | case2 n _ _ e hne =>
    unfold replace
    split
    · exact (hne _ rfl).elim
    · unfold system
      split
      · rename_i h; exact (swap_not hne _ h).elim
      · rfl

theorem replace_row {pub : Nat → Int} {g : Nat} {s : Side} (hk : keep g = true) {n : Nat} {Δ : Ctx} {c : Ty} {e : Tm Δ c} :
    rowFrom pub g s n (replace keep w e) = rowFrom pub g s n e := by
  fun_induction rowFrom pub g s n e with
  | case1 _ _ _ _ ih => exact ih
  | case2 n _ _ e hne =>
    unfold replace
    split
    · exact (hne _ rfl).elim
    · unfold rowFrom
      split
      · rename_i h; exact (swap_not hne _ h).elim
      · rw [swap_atoms, Nat.zero_add, Option.map_map]
        refine congrArg (fun f => Option.map f _) (funext fun a => ?_)
        show s.row (g + 1) (coefs _ (ixs (if keep g then a else w _ g).ts)) (pubSum _ pub (ixs (if keep g then a else w _ g).ts) + (if keep g then a else w _ g).k) = _
        rw [ite_eq_left hk]

theorem replace_equation {pub : Nat → Int} {n : Nat} {Δ : Ctx} {c : Ty} {e : Tm Δ c} : equation pub n (replace keep w e) = equation pub n e := by
  fun_induction equation pub n e with
  | case1 _ _ _ _ ih => exact ih
  | case2 n _ _ e hne =>
    unfold replace
    split
    · exact (hne _ rfl).elim
    · unfold equation
      split
      · rename_i h; exact (swap_not hne _ h).elim
      · rw [swap_after]

theorem mem_atoms {Δ : Ctx} {g : Nat} {s : Side} : ∀ {b : Nat} {as : List (Atom Δ)}, Origin.guard g s ∈ atomOrigins b as ↔ ∃ j a, as[j]? = some a ∧ g = b + j ∧ s ∈ sides a.rel
  | b, [] => ⟨nofun, fun ⟨_, _, h, _⟩ => nomatch h⟩
  | b, a :: as => by
    unfold atomOrigins
    rw [List.mem_append, mem_atoms]
    constructor
    · rintro (h | ⟨j, a', h, rfl, hs⟩)
      · obtain ⟨s', hs, e⟩ := List.mem_map.mp h
        cases e
        exact ⟨0, a, rfl, rfl, hs⟩
      · exact ⟨j + 1, a', h, by omega, hs⟩
    · rintro ⟨j, a', h, rfl, hs⟩
      cases j with
      | zero => cases h; exact .inl (List.mem_map.mpr ⟨s, hs, rfl⟩)
      | succ j => exact .inr ⟨j, a', h, by omega, hs⟩

theorem replace_mem {g : Nat} {s : Side} (hk : keep g = true) {Δ : Ctx} {c : Ty} {e : Tm Δ c} (h : .guard g s ∈ guardOrigins e) : .guard g s ∈ guardOrigins (replace keep w e) := by
  fun_induction guardOrigins e with
  | case1 _ _ _ ih => exact ih h
  | case2 _ _ e hne =>
    obtain ⟨j, a, ha, rfl, hs⟩ := mem_atoms.mp h
    unfold replace
    split
    · exact (hne _ rfl).elim
    · unfold guardOrigins
      split
      · rename_i h; exact (swap_not hne _ h).elim
      · exact mem_atoms.mpr ⟨j, a, by rw [swap_atoms, ha]; exact congrArg some (ite_eq_left hk), rfl, hs⟩

/-! ## The way from the old rows to the new -/

/-- The first place of an origin. -/
def seek (o : Origin) : List Origin → Nat
  | [] => 0
  | x :: xs => if x = o then 0 else seek o xs + 1

theorem seek_at {o : Origin} : ∀ {os : List Origin}, o ∈ os → os[seek o os]? = some o
  | x :: xs, h => by
    unfold seek
    by_cases e : x = o
    · rw [ite_eq_left e, e]; rfl
    · rw [ite_eq_right e]
      exact seek_at ((List.mem_cons.mp h).resolve_left (Ne.symm e))

/-- The number of the row with the same origin. -/
def follow (os os' : List Origin) (i : Nat) : Nat := match os[i]? with
  | some o => seek o os'
  | none => i

variable {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {v : Val c} {D : Derivation} {tbl : Table libXV.Root}

/-- **The row that an origin has.** -/
def rowAt (ρ : Env Γ) (e : Tm Γ c) (v : Val c) : Origin → Option Con
  | .guard g s => rowFrom (numIx ρ) g s 0 e
  | .result .atMost => (valueCons ρ e v)[0]?
  | .result .atLeast => (valueCons ρ e v)[1]?

theorem value_length (ρ : Env Γ) (e : Tm Γ c) (v : Val c) : (valueCons ρ e v).length ≤ 2 := by
  unfold valueCons
  split
  · split
    · exact Nat.le_refl 2
    · exact Nat.zero_le 2
  · exact Nat.zero_le 2

theorem origins_length : (origins ρ e v).length = (valueSystem ρ e v).2.length := by
  have := value_length ρ e v
  show (guardOrigins e ++ _).length = ((system (numIx ρ) 0 e).2 ++ valueCons ρ e v).length
  rw [List.length_append, List.length_append, guardOrigins_length (pub := numIx ρ) (n := 0), List.length_take]
  show _ + min _ 2 = _
  omega

/-- **A row is made from its origin**, also where that is the value's equation. -/
theorem origin_row {i : Nat} {r : Con} (h : (valueSystem ρ e v).2[i]? = some r) : ∃ o, (origins ρ e v)[i]? = some o ∧ rowAt ρ e v o = some r := by
  have hl : (guardOrigins e).length = (system (numIx ρ) 0 e).2.length := guardOrigins_length
  have h2 := value_length ρ e v
  change ((system (numIx ρ) 0 e).2 ++ valueCons ρ e v)[i]? = some r at h
  unfold origins
  rw [List.getElem?_append] at h ⊢
  rw [hl]
  split at h
  · rename_i hi
    rw [ite_eq_left hi]
    obtain ⟨g, s, h1, h3⟩ := guard_row h
    exact ⟨_, h1, h3⟩
  · rename_i hi
    rw [ite_eq_right hi]
    generalize i - (system (numIx ρ) 0 e).2.length = k at h ⊢
    have hk := (List.getElem?_eq_some_iff.mp h).1
    rw [List.getElem?_take, ite_eq_left hk]
    match k, hk with
    | 0, _ => exact ⟨_, rfl, h⟩
    | 1, _ => exact ⟨_, rfl, h⟩
    | k + 2, hk => omega

theorem replace_value_cons : valueCons ρ (replace keep w e) v = valueCons ρ e v := by rw [valueCons_eq, valueCons_eq, replace_equation]

theorem replace_at {o : Origin} (ho : ∀ g s, o = .guard g s → keep g = true) : rowAt ρ (replace keep w e) v o = rowAt ρ e v o := by
  cases o with
  | guard g s => exact replace_row (ho g s rfl)
  | result s => cases s <;> (unfold rowAt; rw [replace_value_cons])

theorem replace_origin {o : Origin} (ho : ∀ g s, o = .guard g s → keep g = true) (h : o ∈ origins ρ e v) : o ∈ origins ρ (replace keep w e) v := by
  unfold origins at h ⊢
  rw [replace_value_cons]
  rcases List.mem_append.mp h with h | h
  · refine List.mem_append_left _ ?_
    cases o with
    | guard g s => exact replace_mem (ho g s rfl) h
    | result s => 
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
      obtain ⟨_, hr⟩ : ∃ r, (system (numIx ρ) 0 e).2[i]? = some r :=
        ⟨_, List.getElem?_eq_getElem (by rw [← guardOrigins_length (e := e)]; exact (List.getElem?_eq_some_iff.mp hi).1)⟩
      obtain ⟨_, _, h', _⟩ := guard_row hr
      rw [h'] at hi; cases hi
  · exact List.mem_append_right _ h

/-- **Each kept row is there again**, under the number that `follow` gives: `at_` and `at_'` say which row an origin has before and after. -/
theorem follow_row {at_ at_' : Origin → Option Con} {os os' : List Origin} {rs rs' : List Con} (hl : os'.length = rs'.length)
    (hr : ∀ (i : Nat) (r : Con), rs[i]? = some r → ∃ o, os[i]? = some o ∧ at_ o = some r) (hr' : ∀ (i : Nat) (r : Con), rs'[i]? = some r → ∃ o, os'[i]? = some o ∧ at_' o = some r)
    {i : Nat} {r : Con} (hk : ∀ o, os[i]? = some o → at_' o = at_ o ∧ o ∈ os') (h : rs[i]? = some r) :
    rs'[follow os os' i]? = some r ∧ os'[follow os os' i]? = os[i]? := by
  obtain ⟨o, ho, h1⟩ := hr i r h
  obtain ⟨he, hm⟩ := hk o ho
  have hs := seek_at hm
  unfold follow
  rw [ho]
  dsimp only
  refine ⟨?_, hs⟩
  have hlt := (List.getElem?_eq_some_iff.mp hs).1
  rw [hl] at hlt
  obtain ⟨o', h2, h3⟩ := hr' _ _ (List.getElem?_eq_getElem hlt)
  rw [hs] at h2
  cases h2
  rw [he, h1] at h3
  rw [List.getElem?_eq_getElem hlt, ← h3]

/-- The guards of a support are kept. -/
def Support.holds (S : Support) (g : Nat) : Bool := decide (g ∈ S.guards)

theorem support_keeps {os : List Origin} {i : Nat} (hi : i ∈ named D) : ∀ o, os[i]? = some o → ∀ g s, o = .guard g s → (support os D).holds g = true := by
  rintro _ h g s rfl
  exact gather_has (List.mem_filterMap.mpr ⟨i, hi, h⟩)

/-- The support of a moved derivation. -/
theorem support_move {os os' : List Origin} {f : Nat → Nat} (h : ∀ i ∈ named D, os'[f i]? = os[i]?) : support os' (move f D) = support os D := by
  have : ∀ {ks : List Nat}, (∀ i ∈ ks, os'[f i]? = os[i]?) → (ks.map f).filterMap (os'[·]?) = ks.filterMap (os[·]?) := by
    intro ks
    induction ks with
    | nil => exact fun _ => rfl
    | cons k ks ih =>
      intro h
      rw [List.map_cons, List.filterMap_cons, List.filterMap_cons, h k (.head _), ih fun i hi => h i (.tail _ hi)]
  exact congrArg gather (named_move (f := f) (D := D) ▸ this h)

/-! ### About every value -/

/-- What the guards behind a contradiction are: numbers only. -/
def guardSupport (e : Tm Γ c) (D : Derivation) : Support := support (guardOrigins e) D

/-- The term in which every guard outside the support is another one. -/
def others (S : Support) (w : Other) (e : Tm Γ c) : Tm Γ c := replace S.holds w e

/-- The derivation about every value, for the term with other guards. -/
def moveGuards (e e' : Tm Γ c) (D : Derivation) : Derivation := move (follow (guardOrigins e) (guardOrigins e')) D

theorem guards_row {w : Other} {i : Nat} (hi : i ∈ named D) {r : Con} (h : (system (numIx ρ) 0 e).2[i]? = some r) :
    (system (numIx ρ) 0 (others (guardSupport e D) w e)).2[follow (guardOrigins e) (guardOrigins (others (guardSupport e D) w e)) i]? = some r ∧
      (guardOrigins (others (guardSupport e D) w e))[follow (guardOrigins e) (guardOrigins (others (guardSupport e D) w e)) i]? = (guardOrigins e)[i]? := by
  have row : ∀ {e : Tm Γ c} (i : Nat) (r : Con), (system (numIx ρ) 0 e).2[i]? = some r → ∃ o, (guardOrigins e)[i]? = some o ∧ rowAt ρ e .bot o = some r :=
    fun i r h => let ⟨g, s, h1, h2⟩ := guard_row h; ⟨.guard g s, h1, h2⟩
  refine follow_row guardOrigins_length row row (fun o ho => ?_) h
  have hk := support_keeps hi o ho
  refine ⟨replace_at hk, ?_⟩
  obtain ⟨g, s, h1, -⟩ := guard_row h
  rw [h1] at ho; cases ho
  exact replace_mem (hk g s rfl) (List.mem_of_getElem? h1)

/-- **All guards outside the support replaced**: the moved derivation is accepted, about every value as before. -/
theorem replace_guards (h : checkGuards ρ e D = none) (w : Other) :
    checkGuards ρ (others (guardSupport e D) w e) (moveGuards e (others (guardSupport e D) w e) D) = none := by
  unfold checkGuards at h ⊢
  have hn : (system (numIx ρ) 0 (others (guardSupport e D) w e)).1 = (system (numIx ρ) 0 e).1 := replace_count
  rw [hn]
  exact move_check h fun i hi r hr => (guards_row hi hr).1

/-- **And it has the same support**: the numbers of the guards haven't changed. -/
theorem replace_guardSupport (h : checkGuards ρ e D = none) (w : Other) :
    guardSupport (others (guardSupport e D) w e) (moveGuards e (others (guardSupport e D) w e) D) = guardSupport e D :=
  support_move fun i hi => let ⟨_, hr⟩ := named_there h i hi; (guards_row hi hr).2

/-- **So the guards of the support exclude every value by themselves**, whatever the others are. -/
theorem replace_excl (h : checkGuards ρ e D = none) (w : Other) : AbsRules.Excl ρ (others (guardSupport e D) w e) := guards_excl (replace_guards h w)

/-- For the command: the same table, the same claim. -/
theorem replace_confirmed (h : confirmAny tbl ρ e (.guards D) = true) (w : Other) :
    confirmAny tbl ρ (others (guardSupport e D) w e) (.guards (moveGuards e (others (guardSupport e D) w e) D)) = true := by
  obtain ⟨-, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hr, h⟩ := Bool.and_eq_true_iff.mp h
  exact Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr ⟨hr, Option.isNone_iff_eq_none.mpr (replace_guards (Option.isNone_iff_eq_none.mp h) w)⟩⟩

/-! ### About one value

The equation of the value stands after the guards, and no guard is part of it. So it stays, also where the support doesn't use it. -/

def valueSupport (ρ : Env Γ) (e : Tm Γ c) (v : Val c) (D : Derivation) : Support := support (origins ρ e v) D

/-- The derivation about one value, for the term with other guards. -/
def moveValue (ρ : Env Γ) (e e' : Tm Γ c) (v : Val c) (D : Derivation) : Derivation := move (follow (origins ρ e v) (origins ρ e' v)) D

theorem value_row {w : Other} {i : Nat} (hi : i ∈ named D) {r : Con} (h : (valueSystem ρ e v).2[i]? = some r) :
    (valueSystem ρ (others (valueSupport ρ e v D) w e) v).2[follow (origins ρ e v) (origins ρ (others (valueSupport ρ e v D) w e) v) i]? = some r ∧
      (origins ρ (others (valueSupport ρ e v D) w e) v)[follow (origins ρ e v) (origins ρ (others (valueSupport ρ e v D) w e) v) i]? = (origins ρ e v)[i]? :=
  follow_row origins_length (fun _ _ => origin_row) (fun _ _ => origin_row)
    (fun o ho => ⟨replace_at (support_keeps hi o ho), replace_origin (support_keeps hi o ho) (List.mem_of_getElem? ho)⟩) h

/-- **All guards outside the support replaced, about one value**: the moved derivation is accepted, for the same value. -/
theorem replace_value (h : checkValue ρ e v D = none) (w : Other) :
    checkValue ρ (others (valueSupport ρ e v D) w e) v (moveValue ρ e (others (valueSupport ρ e v D) w e) v D) = none := by
  unfold checkValue at h ⊢
  have hn : (valueSystem ρ (others (valueSupport ρ e v D) w e) v).1 = (valueSystem ρ e v).1 := replace_count
  rw [hn]
  exact move_check h fun i hi r hr => (value_row hi hr).1

theorem replace_valueSupport (h : checkValue ρ e v D = none) (w : Other) :
    valueSupport ρ (others (valueSupport ρ e v D) w e) v (moveValue ρ e (others (valueSupport ρ e v D) w e) v D) = valueSupport ρ e v D :=
  support_move fun i hi => let ⟨_, hr⟩ := named_there h i hi; (value_row hi hr).2

theorem replace_not (h : checkValue ρ e v D = none) (hv : Total v) (w : Other) : ¬ Derives ρ (others (valueSupport ρ e v D) w e) v := value_excl (replace_value h w) hv

/-- **A support without the equation is about every value.** -/
theorem without_equation (h : checkValue ρ e v D = none) (hs : (valueSupport ρ e v D).value = false) : checkGuards ρ e D = none := by
  have hl : (guardOrigins e).length = (system (numIx ρ) 0 e).2.length := guardOrigins_length
  refine (check_same fun i hi => ?_).trans h
  obtain ⟨r, hr⟩ := named_there h i hi
  have hi' : i < (system (numIx ρ) 0 e).2.length := by
    refine Nat.lt_of_not_le fun hn => ?_
    obtain ⟨o, ho, -⟩ := origin_row hr
    have hv : (valueSupport ρ e v D).has o = true := gather_has (List.mem_filterMap.mpr ⟨i, hi, ho⟩)
    unfold origins at ho
    rw [List.getElem?_append_right (hl ▸ hn)] at ho
    have := List.mem_of_mem_take (List.mem_of_getElem? ho)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl <;> exact absurd (hv.symm.trans hs) nofun
  exact (List.getElem?_append_left hi').symm

end Terms

end Cleap.Bridge.M108Support
