import Cleap.Bridge.M149Multipliers
import Cleap.Bridge.M15Sum

/-!
# Cleap.Bridge.M158Value: the guards behind multipliers for one value (step M158, an experiment)

doc/TASK-LEAN-AFTER-1201.md M158; doc/reports/REPORT-M158.md. Step M149 shows the guards behind a list with one multiplier for each guard. Evidence for one value (step M15) has one for each **row**: an equation among the
guards has two rows, and the last two rows say that the result is at most the requested value, and at least. So a place in the list isn't a guard's number, and the value may be part of the reason.

* `shown`: the guards that own a row with a multiplier other than 0, and whether a row of the value has one. `rest`: the multipliers of the rows that stay, with the zero of an equation's other row.
* `shorter_check`: **the same rule accepts them for the term with the shown guards alone.** Where no row of the value is active, that is the rule for all values.
* `settle`: the two rows of an equation undo each other, so only the difference of their multipliers counts. After that at most one row of the value is active.
* `Scope`: what is excluded, read from the value's two multipliers: every value, all up to the requested one, or all from it on. `shorter_scope`, `others_scope`: **that much is excluded** on the shorter term, and on
  the original with any other guards in the place of those that aren't shown. `one_side`, `between_none`: so a value between two results never has such evidence.
* `value_needed`: as soon as the query has any result, no accepted list leaves the value out.
* `places_shown`, `rest_row`: guard `j` of the shorter term is the `j`-th that is shown, and each multiplier has come with its row.
* `explain`: the original list is checked first.

A list that is shown is enough. It isn't claimed to be smallest. Only a sum at the top of the evidence is read, not one inside a case split. No rule, table, command or message reads this module.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M158Value

open Cleap.Bridge.LeastPoint hiding Row places
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.AbsRules (leadAtoms Excl)
open Cleap.Bridge.AbsCases (lin2 admits)
open Cleap.Bridge.M13Sum (combine sumOk sumOk_sound)
open Cleap.Bridge.M15Sum (valueSumOk valueCons_rows)
open Cleap.Bridge.M98Source (Origin guardOrigins guardOrigins_length origins valueCons_eq)
open Cleap.Bridge.M108Support (Support Other others replace swap gather gather_has gather_from gather_rises)
open Cleap.Bridge.M122Source
open Cleap.Bridge.M140Shown (requestOrigins tagged_origins guard_origin equation_none)
open Cleap.Bridge.M149Multipliers (taken guards mem_guards)

/-! ## Rows that are taken 0 times -/

section Combine

variable {n : Nat}

/-- Only the coefficients and the constant of a row are read, not its guard's number. -/
theorem combine_bare : ∀ {cs cs' : List Con} {ls : List Int}, cs.map bare = cs'.map bare → combine n cs ls = combine n cs' ls
  | [], [], _, _ => rfl
  | [], _ :: _, _, h | _ :: _, [], _, h => nomatch h
  | _ :: _, _ :: _, [], _ => rfl
  | c :: cs, c' :: cs', l :: ls, h => by
    obtain ⟨h1, h2⟩ := List.cons.inj h
    obtain ⟨h3, h4⟩ := Prod.mk.inj h1
    have h3 : c.cs = c'.cs := h3
    have h4 : c.k = c'.k := h4
    unfold combine
    rw [combine_bare h2, h3, h4]

/-- **Rows with the multiplier 0 can go.** Not all of them have to. -/
theorem combine_keep {keep : Nat → Bool} : ∀ {cs : List Con} {ls : List Int} {g : Nat} {p : List Int × Int}, (∀ i l, ls[i]? = some l → l ≠ 0 → keep (g + i) = true) →
    combine n cs ls = some p → combine n (keepFrom keep g cs) (keepFrom keep g ls) = some p
  | [], [], _, _, _, h => h
  | [], _ :: _, _, _, _, h | _ :: _, [], _, _, _, h => nomatch h
  | c :: cs, l :: ls, g, p, hk, h => by
    have hs : ∀ i l, ls[i]? = some l → l ≠ 0 → keep (g + 1 + i) = true := fun i l hi hl => by
      rw [Nat.add_right_comm]; exact hk (i + 1) l hi hl
    unfold combine at h
    split at h
    · cases h
    · rename_i A K hq
      have ih := combine_keep hs hq
      unfold keepFrom
      by_cases hg : keep g = true
      · rw [ite_eq_left hg, ite_eq_left hg]
        unfold combine
        rw [ih]
        exact h
      · rw [ite_eq_right hg, ite_eq_right hg, ih]
        have hl : l = 0 := Decidable.byContradiction fun hl => hg (hk 0 l rfl hl)
        rw [ite_eq_left hl] at h
        exact h

theorem taken_of {ls : List Int} {i : Nat} {l : Int} (h : ls[i]? = some l) (hl : l ≠ 0) : taken ls i = true := by
  unfold taken; rw [h]; exact decide_eq_true hl

theorem combine_none {p : List Nat} {gs : List Con} {ls : List Int} (h : sumOk gs p ls = true) : ∃ q, combine p.length gs ls = some q := by
  unfold sumOk at h
  cases hc : combine p.length gs ls with
  | none => rw [hc] at h; cases h
  | some q => exact ⟨q, rfl⟩

/-- The check reads no more than the sum. -/
theorem sumOk_same {p : List Nat} {gs gs' : List Con} {ls ls' : List Int} (h : combine p.length gs ls = combine p.length gs' ls') : sumOk gs p ls = sumOk gs' p ls' := by
  unfold sumOk; rw [h]

theorem sumOk_keep {keep : Nat → Bool} {p : List Nat} {gs : List Con} {ls : List Int} (hk : ∀ i, taken ls i = true → keep i = true) (h : sumOk gs p ls = true) :
    sumOk (keepFrom keep 0 gs) p (keepFrom keep 0 ls) = true := by
  obtain ⟨q, hq⟩ := combine_none h
  rw [← sumOk_same (hq.trans (combine_keep (keep := keep) (g := 0) (fun i l hi hl => by rw [Nat.zero_add]; exact hk i (taken_of hi hl)) hq).symm)]
  exact h

/-- **No numbers satisfy all rows that are taken.** -/
theorem taken_refutes {gs : List Con} {ls : List Int} (h : sumOk gs (List.replicate n 0) ls = true) {y : List Nat} (hl : y.length = n) (hy : ∀ i c, gs[i]? = some c → taken ls i = true → c.holds y = true) : False := by
  refine sumOk_sound (sumOk_keep (keep := taken ls) (fun _ h => h) h) (y := y) (fun c hc => ?_) (hl ▸ LE.zeros y)
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hc
  rw [keepFrom_at] at hj
  obtain ⟨i, hi, hj⟩ := Option.bind_eq_some_iff.mp hj
  exact hy i c hj (mem_placesFrom.mp (List.mem_of_getElem? hi)).2.2

theorem keepFrom_map {α β : Type} {f : α → β} {keep : Nat → Bool} : ∀ {as : List α} {g : Nat}, keepFrom keep g (as.map f) = (keepFrom keep g as).map f
  | [], _ => rfl
  | a :: as, g => by
    rw [List.map_cons]
    unfold keepFrom
    split <;> rw [keepFrom_map] <;> rfl

/-! ## Opposite rows

An equation has two rows, and one is the other with all signs changed. The same holds for the value. So of their two multipliers only the difference counts. -/

/-- The rows `i` and `i + 1` taken as seldom as possible: one of the two multipliers becomes 0. -/
def cancelAt : Nat → List Int → List Int
  | 0, a :: b :: ls => (a - min a b) :: (b - min a b) :: ls
  | i + 1, l :: ls => l :: cancelAt i ls
  | _, ls => ls

def opposite (c c' : Con) : Bool := decide (c'.cs = c.cs.map (-·)) && decide (c'.k = -c.k)

/-- Whether row `i` and the next are opposite. -/
def facing (gs : List Con) (i : Nat) : Bool := match gs[i]?, gs[i + 1]? with
  | some c, some c' => opposite c c'
  | _, _ => false

/-- **The same sum without rows that undo each other.** -/
def net (gs : List Con) (ls : List Int) : List Int := (List.range (gs.length - 1)).foldl (fun ls i => if facing gs i then cancelAt i ls else ls) ls

theorem lin2_opposite {a b : Int} : ∀ {cs A : List Int}, lin2 a cs 1 (lin2 b (cs.map (-·)) 1 A) = lin2 (a - b) cs 1 A
  | [], _ | _ :: _, [] => rfl
  | c :: cs, x :: xs => by
    show (a * c + 1 * (b * -c + 1 * x)) :: lin2 a cs 1 (lin2 b (cs.map (-·)) 1 xs) = ((a - b) * c + 1 * x) :: lin2 (a - b) cs 1 xs
    rw [lin2_opposite]
    refine congrArg (· :: _) ?_
    rw [Int.sub_mul, Int.mul_neg]; omega

theorem lin2_neg {b : Int} : ∀ {cs A : List Int}, lin2 b (cs.map (-·)) 1 A = lin2 (-b) cs 1 A
  | [], _ | _ :: _, [] => rfl
  | c :: cs, x :: xs => by
    show (b * -c + 1 * x) :: lin2 b (cs.map (-·)) 1 xs = (-b * c + 1 * x) :: lin2 (-b) cs 1 xs
    rw [lin2_neg, Int.mul_neg, Int.neg_mul]

theorem lin2_none : ∀ {cs A : List Int}, cs.length = A.length → lin2 0 cs 1 A = A
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => nomatch h
  | c :: cs, x :: xs, h => by
    show (0 * c + 1 * x) :: lin2 0 cs 1 xs = _
    rw [lin2_none (Nat.succ.inj h)]
    refine congrArg (· :: _) ?_
    omega

theorem admits_pos {l : Int} : admits .le l = true ↔ 0 ≤ l := decide_eq_true_iff

theorem combine_cancel : ∀ {i : Nat} {gs : List Con} {ls : List Int} {p : List Int × Int}, facing gs i = true → combine n gs ls = some p → combine n gs (cancelAt i ls) = some p
  | i + 1, [], ls, p, hf, h => nomatch hf
  | i + 1, c :: cs, [], p, _, h => nomatch h
  | i + 1, c :: cs, l :: ls, p, hf, h => by
    unfold combine at h
    show combine n (c :: cs) (l :: cancelAt i ls) = some p
    split at h
    · cases h
    · rename_i A K hq
      unfold combine
      rw [combine_cancel (i := i) hf hq]
      exact h
  | 0, [], _, _, hf, _ | 0, [_], _, _, hf, _ => nomatch hf
  | 0, _ :: _ :: _, [], _, _, h => nomatch h
  | 0, _ :: _ :: _, [_], _, _, h => nomatch h
  | 0, c :: c' :: cs, a :: b :: ls, p, hf, h => by
    have hf := Bool.and_eq_true_iff.mp (show opposite c c' = true from hf)
    have h1 : c'.cs = c.cs.map (-·) := of_decide_eq_true hf.1
    have h2 : c'.k = -c.k := of_decide_eq_true hf.2
    show combine n (c :: c' :: cs) ((a - min a b) :: (b - min a b) :: ls) = some p
    unfold combine at h ⊢
    unfold combine at h ⊢
    cases hq : combine n cs ls with
    | none => rw [hq] at h; cases h
    | some q =>
      obtain ⟨A, K⟩ := q
      have hA := M13Sum.combine_length hq
      rw [hq] at h
      dsimp only at h ⊢
      by_cases hb : b = 0
      · subst hb
        rw [ite_eq_left rfl] at h
        dsimp only at h
        have ha : 0 ≤ a := by
          split at h
          · omega
          · split at h
            · rename_i hg; exact admits_pos.mp (Bool.and_eq_true_iff.mp hg).1
            · cases h
        rw [show min a 0 = 0 by omega, Int.sub_zero, Int.sub_zero, ite_eq_left rfl]
        exact h
      · rw [ite_eq_right hb] at h
        split at h
        · cases h
        · rename_i A' K' hg
          split at hg
          · rename_i hgb
            cases hg
            have hgb := Bool.and_eq_true_iff.mp hgb
            have hb0 := admits_pos.mp hgb.1
            by_cases ha : a = 0
            · subst ha
              rw [ite_eq_left rfl] at h
              cases h
              rw [show min 0 b = 0 by omega, Int.sub_zero, Int.sub_zero, ite_eq_right hb, ite_eq_left (Bool.and_eq_true_iff.mpr hgb)]
              dsimp only
              rw [ite_eq_left rfl]
            · rw [ite_eq_right ha] at h
              split at h
              · rename_i hga
                cases h
                have hga := Bool.and_eq_true_iff.mp hga
                have ha0 := admits_pos.mp hga.1
                have hl : c.cs.length = A.length := (eq_of_beq hga.2).trans hA.symm
                rw [h1, h2, lin2_opposite]
                by_cases hab : a ≤ b
                · rw [show min a b = a by omega, Int.sub_self]
                  by_cases he : b - a = 0
                  · rw [ite_eq_left he]
                    dsimp only
                    rw [ite_eq_left rfl, show a - b = 0 by omega, lin2_none hl, show b = a by omega, Int.mul_neg]
                    exact congrArg (fun k => some (A, k)) (by omega)
                  · rw [ite_eq_right he, ite_eq_left (Bool.and_eq_true_iff.mpr ⟨admits_pos.mpr (by omega), h1 ▸ hgb.2⟩)]
                    dsimp only
                    rw [ite_eq_left rfl, lin2_neg, show -(b - a) = a - b by omega]
                    exact congrArg (fun k => some (lin2 (a - b) c.cs 1 A, k)) (by rw [Int.sub_mul, Int.mul_neg, Int.mul_neg]; omega)
                · rw [show min a b = b by omega, Int.sub_self, ite_eq_left rfl]
                  dsimp only
                  rw [ite_eq_right (by omega), ite_eq_left (Bool.and_eq_true_iff.mpr ⟨admits_pos.mpr (by omega), hga.2⟩)]
                  exact congrArg (fun k => some (lin2 (a - b) c.cs 1 A, k)) (by rw [Int.sub_mul, Int.mul_neg]; omega)
              · cases h
          · cases hg

/-- **Nothing is lost.** -/
theorem combine_net {gs : List Con} {ls : List Int} {p : List Int × Int} (h : combine n gs ls = some p) : combine n gs (net gs ls) = some p := by
  unfold net
  generalize List.range (gs.length - 1) = is
  induction is generalizing ls with
  | nil => exact h
  | cons i is ih =>
    rw [List.foldl_cons]
    refine ih ?_
    split
    · rename_i hf; exact combine_cancel hf h
    · exact h

/-- After that one of two neighbours isn't taken. -/
theorem cancelAt_apart : ∀ {i : Nat} {ls : List Int}, ¬ (taken (cancelAt i ls) i = true ∧ taken (cancelAt i ls) (i + 1) = true)
  | i + 1, _ :: ls => cancelAt_apart (i := i) (ls := ls)
  | 0, [] | _ + 1, [] => fun h => nomatch h.1
  | 0, [_] => fun h => nomatch h.2
  | 0, a :: b :: ls => fun ⟨h1, h2⟩ => by
    have h1 : a - min a b ≠ 0 := of_decide_eq_true h1
    have h2 : b - min a b ≠ 0 := of_decide_eq_true h2
    omega

end Combine

/-! ## Fewer guards leave more results -/

section Terms

variable {keep : Nat → Bool} {w : Other}

theorem dropFrom_derives {g : Nat} {Δ : Ctx} {c : Ty} {e : Tm Δ c} : ∀ {σ : Env Δ} {v : Val c}, Derives σ e v → Derives σ (dropFrom keep g e) v := by
  fun_induction dropFrom keep g e with
  | case1 g Δ c rel ts k e hk ih =>
    intro σ v h
    rcases Derives.guard_iff.mp h with h | ⟨h1, h2⟩
    · exact Derives.guard_iff.mpr (.inl h)
    · exact Derives.guard_iff.mpr (.inr ⟨h1, ih h2⟩)
  | case2 g Δ c rel ts k e hk ih =>
    intro σ v h
    rcases Derives.guard_iff.mp h with rfl | ⟨-, h2⟩
    · exact .bot
    · exact ih h2
  | case3 => exact id

/-- **A result stays one when guards are left out.** -/
theorem drop_derives {Δ : Ctx} {c : Ty} {e : Tm Δ c} : ∀ {σ : Env Δ} {v : Val c}, Derives σ e v → Derives σ (drop keep e) v := by
  fun_induction drop keep e with
  | case1 _ _ _ ih =>
    intro σ v h
    obtain ⟨u, h1, h2⟩ := Derives.let_iff.mp h
    exact Derives.let_iff.mpr ⟨u, h1, ih h2⟩
  | case2 => exact dropFrom_derives

theorem dropFrom_swap {g : Nat} {Δ : Ctx} {c : Ty} {e : Tm Δ c} : dropFrom keep g (swap keep w g e) = dropFrom keep g e := by
  fun_induction swap keep w g e with
  | case1 g Δ c rel ts k e a ih =>
    unfold dropFrom
    split
    · rename_i hk
      show Tm.guard (.atom a.rel a.ts a.k) _ = _
      rw [show a = ⟨rel, ts, k⟩ from ite_eq_left hk, ih]
    · exact ih
  | case2 => rfl

theorem swap_flat {g : Nat} {Δ : Ctx} {c : Ty} {e : Tm Δ c} {body : Tm (.nat :: Δ) c} (h : swap keep w g e = .let_ .free body) : e = .let_ .free body := by
  fun_induction swap keep w g e with
  | case1 => cases h
  | case2 => exact h

theorem drop_flat {Δ : Ctx} {c : Ty} {e : Tm Δ c} (h : ∀ body, e = .let_ (a := .nat) .free body → False) : drop keep e = dropFrom keep 0 e := by
  unfold drop
  split
  · exact (h _ rfl).elim
  · rfl

/-- **What stands in the place of the guards that go plays no part.** -/
theorem drop_replace {Δ : Ctx} {c : Ty} {e : Tm Δ c} : drop keep (replace keep w e) = drop keep e := by
  fun_induction replace keep w e with
  | case1 _ _ _ ih => exact congrArg (Tm.let_ .free) ih
  | case2 _ _ e hne =>
    rw [drop_flat hne, drop_flat fun body h => hne body (swap_flat h), dropFrom_swap]

end Terms

/-! ## What is shown -/

section Request

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {ls : List Int}

/-- **The guards to show**, by their numbers in the term, and whether the requested value plays a part. -/
def shown (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (ls : List Int) : Support := gather ((guards ls).filterMap ((requestOrigins ρ e (some v))[·]?))

/-- Whether a row stays: its guard is shown, or it is the value's and the value is shown. -/
def stays (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (ls : List Int) (i : Nat) : Bool := (tagged ρ e (some v))[i]?.any fun t => kept (shown ρ e v ls).holds (shown ρ e v ls).value t.1

/-- The multipliers of the rows that stay. -/
def rest (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (ls : List Int) : List Int := keepFrom (stays ρ e v ls) 0 ls

/-- The term with the shown guards alone. -/
def shorter (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (ls : List Int) : Tm Γ a := drop (shown ρ e v ls).holds e

/-- The rule for the evidence that is left: about the value, or about all values from the guards alone. -/
def accepts (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (value : Bool) (ls : List Int) : Bool :=
  if value then valueSumOk ρ e v ls else sumOk (system (numIx ρ) 0 e).2 (List.replicate (system (numIx ρ) 0 e).1 0) ls

/-- The row of a multiplier other than 0, with its origin, stays. -/
theorem taken_kept {i : Nat} (hi : taken ls i = true) {t : Origin × M23Round.Row} (ht : (tagged ρ e (some v))[i]? = some t) :
    kept (shown ρ e v ls).holds (shown ρ e v ls).value t.1 = true := by
  have : (shown ρ e v ls).has t.1 = true := by
    refine gather_has (List.mem_filterMap.mpr ⟨i, mem_guards.mpr hi, ?_⟩)
    rw [← tagged_origins, List.getElem?_map, ht]; rfl
  cases ho : t.1 <;> rw [ho] at this <;> exact this

theorem rows_count : (tagged ρ e (some v)).length = (valueSystem ρ e v).2.length := by
  have := congrArg List.length (tagged_rows (ρ := ρ) (e := e) (some v))
  rwa [List.length_map, List.length_map] at this

/-- An accepted list has one multiplier for each row. -/
theorem accepted_length (h : valueSumOk ρ e v ls = true) : ls.length = (valueSystem ρ e v).2.length :=
  Decidable.byContradiction fun hl => by
    obtain ⟨q, hq⟩ := combine_none (Bool.and_eq_true_iff.mp h).2
    rw [M15Sum.combine_none_length hl] at hq; cases hq

theorem taken_bound {i : Nat} (hi : taken ls i = true) : i < ls.length := by
  unfold taken at hi
  cases hl : ls[i]? with
  | none => rw [hl] at hi; cases hi
  | some _ => exact (List.getElem?_eq_some_iff.mp hl).1

theorem taken_stays (h : valueSumOk ρ e v ls = true) {i : Nat} (hi : taken ls i = true) : stays ρ e v ls i = true := by
  have hb : i < (tagged ρ e (some v)).length := by rw [rows_count, ← accepted_length h]; exact taken_bound hi
  unfold stays
  rw [List.getElem?_eq_getElem hb]
  exact taken_kept hi (List.getElem?_eq_getElem hb)

theorem shown_guard {g : Nat} (hg : g ∈ (shown ρ e v ls).guards) : ∃ i s, taken ls i = true ∧ (requestOrigins ρ e (some v))[i]? = some (.guard g s) :=
  let ⟨s, hs⟩ := gather_from.1 g hg
  let ⟨i, hi, ho⟩ := List.mem_filterMap.mp hs
  ⟨i, s, mem_guards.mp hi, ho⟩

theorem shown_bound {g : Nat} (hg : g ∈ (shown ρ e v ls).guards) : g < guardCount e := by
  obtain ⟨i, s, -, ho⟩ := shown_guard hg
  rcases List.mem_append.mp (List.mem_of_getElem? ho) with ho | ho
  · obtain ⟨_, _, h, hb⟩ := guard_origin _ ho; cases h; exact hb
  · rcases List.mem_cons.mp (List.mem_of_mem_take ho) with h | h
    · cases h
    · cases List.mem_singleton.mp h

/-- **No private number moves to the front**: with no guard shown, the value's equation is read, and then nothing is bound after the guards. -/
theorem clear_shown (h : valueSumOk ρ e v ls = true) : Clear (shown ρ e v ls).holds e := by
  cases hg : (shown ρ e v ls).guards with
  | cons g gs =>
    have hm : g ∈ (shown ρ e v ls).guards := by rw [hg]; exact .head _
    exact clear_of_kept (shown_bound hm) (decide_eq_true hm)
  | nil =>
    refine clear_of_after fun body hb => ?_
    obtain ⟨cs, k, m, he, -⟩ := valueCons_rows (Bool.not_eq_true' _ |>.mp (Bool.and_eq_true_iff.mp h).1)
    rw [equation_none hb] at he; cases he

/-! ## The same rule on the shorter term -/

/-- The rows of what is still asked are the rows that stay. -/
theorem shorter_rows (h : valueSumOk ρ e v ls = true) : (request ρ (shorter ρ e v ls) (if (shown ρ e v ls).value then some v else none)).2.map bare =
    (keepFrom (stays ρ e v ls) 0 (valueSystem ρ e v).2).map bare := by
  have ht := congrArg (List.map Prod.snd) (M140Shown.tagged_shown (v? := some v) (value := (shown ρ e v ls).value) (clear_shown h) (ρ := ρ))
  rw [List.map_map, List.map_map] at ht
  have ht : (tagged ρ (shorter ρ e v ls) _).map Prod.snd = ((tagged ρ e (some v)).filter _).map Prod.snd := ht
  rw [← tagged_rows, ht, filter_keepFrom (keep := stays ρ e v ls) (g := 0) fun i _ => by rw [Nat.zero_add]; rfl, ← keepFrom_map, tagged_rows, keepFrom_map]
  rfl

/-- **The multipliers that are left are accepted for the shorter term**, by the same rule. Without a row of the value it is the rule for all values. -/
theorem shorter_check (h : valueSumOk ρ e v ls = true) : accepts ρ (shorter ρ e v ls) v (shown ρ e v ls).value (rest ρ e v ls) = true := by
  have hc := clear_shown h
  have hs : sumOk (request ρ (shorter ρ e v ls) (if (shown ρ e v ls).value then some v else none)).2 (List.replicate (system (numIx ρ) 0 e).1 0) (rest ρ e v ls) = true := by
    rw [sumOk_same (combine_bare (shorter_rows h))]
    exact sumOk_keep (fun i hi => taken_stays h hi) (Bool.and_eq_true_iff.mp h).2
  have hn : (system (numIx ρ) 0 (shorter ρ e v ls)).1 = (system (numIx ρ) 0 e).1 := drop_system hc
  unfold accepts
  cases hv : (shown ρ e v ls).value with
  | false =>
    rw [hv] at hs
    show sumOk _ (List.replicate (system (numIx ρ) 0 (shorter ρ e v ls)).1 0) _ = true
    rw [hn]; exact hs
  | true =>
    rw [hv] at hs
    refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
    · have : valueCons ρ (shorter ρ e v ls) v = valueCons ρ e v := by rw [valueCons_eq, valueCons_eq, shorter, drop_equation hc]
      rw [this]; exact (Bool.and_eq_true_iff.mp h).1
    · show sumOk _ (List.replicate (system (numIx ρ) 0 (shorter ρ e v ls)).1 0) _ = true
      rw [hn]; exact hs

/-! ## What is excluded -/

/-- What evidence for one value excludes. There is no case for this value alone (`one_side`). -/
inductive Scope where
  /-- There is no result at all. The value plays no part. -/
  | every
  /-- The requested value and all below it. -/
  | upTo
  /-- The requested value and all above it. -/
  | from
  deriving DecidableEq, Repr

/-- **From the value's two rows**, the last ones: "at most" and "at least". -/
def scope (ρ : Env Γ) (e : Tm Γ a) (ls : List Int) : Scope :=
  let r := (system (numIx ρ) 0 e).2.length
  match taken ls r, taken ls (r + 1) with
  | false, false => .every
  | true, _ => .upTo
  | false, true => .from

/-- What it says about the term `e`, asked for `v`. -/
def Scope.Means (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : Scope → Prop
  | .every => Excl ρ e
  | .upTo => ∀ {v' : Val a} {m m' : Nat}, Total v' → v.num? = some m → v'.num? = some m' → m' ≤ m → ¬ Derives ρ e v'
  | .from => ∀ {v' : Val a} {m m' : Nat}, Total v' → v.num? = some m → v'.num? = some m' → m ≤ m' → ¬ Derives ρ e v'

/-- Not both rows of the value are taken. -/
def Apart (ρ : Env Γ) (e : Tm Γ a) (ls : List Int) : Prop := ¬ (taken ls (system (numIx ρ) 0 e).2.length = true ∧ taken ls ((system (numIx ρ) 0 e).2.length + 1) = true)

instance : Decidable (Apart ρ e ls) := inferInstanceAs (Decidable (¬ _))

/-- The row of a shown guard is a row of the shorter term. -/
theorem guard_row (h : valueSumOk ρ e v ls = true) {i : Nat} {c : Con} (hc : (system (numIx ρ) 0 e).2[i]? = some c) (hi : taken ls i = true) :
    ∃ c' ∈ (system (numIx ρ) 0 (shorter ρ e v ls)).2, bare c' = bare c := by
  have hr : ((guardRows (numIx ρ) 0 e).map (·.2))[i]? = some (bare c) := by rw [guardRows_bare, List.getElem?_map, hc]; rfl
  rw [List.getElem?_map] at hr
  obtain ⟨t, ht, htc⟩ := Option.map_eq_some_iff.mp hr
  have ht' : (tagged ρ e (some v))[i]? = some t := (List.getElem?_append_left (List.getElem?_eq_some_iff.mp ht).1).trans ht
  have hk := taken_kept hi ht'
  have hk' : kept (shown ρ e v ls).holds false t.1 = true := by
    have : t.1 ∈ guardOrigins e := by rw [← M140Shown.guardRows_origins (pub := numIx ρ) (n := 0)]; exact List.mem_map.mpr ⟨t, List.mem_of_getElem? ht, rfl⟩
    obtain ⟨g, s, ho, -⟩ := guard_origin _ this
    rw [ho] at hk ⊢; exact hk
  have hm : (some t.1, t.2) ∈ ((guardRows (numIx ρ) 0 e).filter fun t => kept (shown ρ e v ls).holds false t.1).map fun t => (some t.1, t.2) :=
    List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨List.mem_of_getElem? ht, hk'⟩, rfl⟩
  rw [← guardRows_drop (clear_shown h)] at hm
  obtain ⟨t', ht', e'⟩ := List.mem_map.mp hm
  have : t'.2 ∈ (guardRows (numIx ρ) 0 (shorter ρ e v ls)).map (·.2) := List.mem_map.mpr ⟨t', ht', rfl⟩
  rw [guardRows_bare] at this
  obtain ⟨c', hc', e2⟩ := List.mem_map.mp this
  exact ⟨c', hc', e2.trans ((congrArg Prod.snd e').trans htc)⟩

/-- **A result of the shorter term is on the other side of an active row of the value.** -/
theorem result_beyond (h : valueSumOk ρ e v ls = true) {v' : Val a} (hv : Total v') (hd : Derives ρ (shorter ρ e v ls) v') : ∃ m m' : Nat, v.num? = some m ∧ v'.num? = some m' ∧
    ¬ ((taken ls (system (numIx ρ) 0 e).2.length = true → m' ≤ m) ∧ (taken ls ((system (numIx ρ) 0 e).2.length + 1) = true → m ≤ m')) := by
  obtain ⟨cs, k, m, he, hm, hr, -⟩ := valueCons_rows (Bool.not_eq_true' _ |>.mp (Bool.and_eq_true_iff.mp h).1)
  have hc := clear_shown h
  obtain ⟨y, m', h1, h2, h3, h4, h5⟩ := equation_sol (Under.zero ρ) hv hd ((drop_equation hc).trans he)
  refine ⟨m, m', hm, h4, fun ⟨hlo, hhi⟩ => taken_refutes (Bool.and_eq_true_iff.mp h).2 (y := y) (h1.trans (drop_system hc)) fun i c hi ht => ?_⟩
  have hi : ((system (numIx ρ) 0 e).2 ++ valueCons ρ e v)[i]? = some c := hi
  by_cases hlt : i < (system (numIx ρ) 0 e).2.length
  · rw [List.getElem?_append_left hlt] at hi
    obtain ⟨c', hm', hb⟩ := guard_row h hi ht
    obtain ⟨hb1, hb2⟩ := Prod.mk.inj hb
    have := h2 c' hm'
    unfold Con.holds at this ⊢
    rwa [show c'.cs = c.cs from hb1, show c'.k = c.k from hb2] at this
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt), hr] at hi
    match hj : i - (system (numIx ρ) 0 e).2.length with
    | 0 =>
      rw [hj] at hi; cases hi
      have := hlo (by rw [show (system (numIx ρ) 0 e).2.length = i by omega]; exact ht)
      exact decide_eq_true (by show dot cs y + (k - m) ≤ 0; omega)
    | 1 =>
      rw [hj] at hi; cases hi
      have := hhi (by rw [show (system (numIx ρ) 0 e).2.length + 1 = i by omega]; exact ht)
      exact decide_eq_true (by show dot (cs.map (-·)) y + (m - k) ≤ 0; rw [dot_neg]; omega)
    | j + 2 => rw [hj] at hi; cases hi

/-- **The scope is right on the term with the shown guards alone**, where not both rows of the value are taken. -/
theorem shorter_scope (h : valueSumOk ρ e v ls = true) (hn : Apart ρ e ls) : (scope ρ e ls).Means ρ (shorter ρ e v ls) v := by
  unfold scope
  dsimp only
  have key := fun {v' : Val a} (hv : Total v') hd => result_beyond h (v' := v') hv hd
  split
  · rename_i h1 h2
    intro v' hv hd
    obtain ⟨m, m', -, -, hr⟩ := key hv hd
    exact hr ⟨fun h => absurd (h1.symm.trans h) nofun, fun h => absurd (h2.symm.trans h) nofun⟩
  · rename_i h1
    intro v' m m' hv hm hm' hl hd
    obtain ⟨_, _, e1, e2, hr⟩ := key hv hd
    cases hm.symm.trans e1; cases hm'.symm.trans e2
    exact hr ⟨fun _ => hl, fun h => absurd ⟨h1, h⟩ hn⟩
  · rename_i h1 h2
    intro v' m m' hv hm hm' hl hd
    obtain ⟨_, _, e1, e2, hr⟩ := key hv hd
    cases hm.symm.trans e1; cases hm'.symm.trans e2
    exact hr ⟨fun h => absurd (h1.symm.trans h) nofun, fun _ => hl⟩

/-- What is excluded with fewer guards is excluded with all. -/
theorem Scope.Means.of_drop {keep : Nat → Bool} {s : Scope} (h : s.Means ρ (drop keep e) v) : s.Means ρ e v := by
  cases s with
  | every => exact fun v' hv hd => h v' hv (drop_derives hd)
  | upTo => exact fun hv hm hm' hl hd => h hv hm hm' hl (drop_derives hd)
  | «from» => exact fun hv hm hm' hl hd => h hv hm hm' hl (drop_derives hd)

/-- **And on the original**, whatever stands in the place of the guards that aren't shown. -/
theorem others_scope (h : valueSumOk ρ e v ls = true) (hn : Apart ρ e ls) (w : Other) : (scope ρ e ls).Means ρ (others (shown ρ e v ls) w e) v := by
  refine Scope.Means.of_drop (keep := (shown ρ e v ls).holds) ?_
  unfold others
  rw [drop_replace]
  exact shorter_scope h hn

theorem original_scope (h : valueSumOk ρ e v ls = true) (hn : Apart ρ e ls) : (scope ρ e ls).Means ρ e v := (shorter_scope h hn).of_drop

/-! ## When the value may be left out -/

/-- The value's rows are the last two. -/
theorem value_origin (h : valueSumOk ρ e v ls = true) {i : Nat} : (∃ s, (requestOrigins ρ e (some v))[i]? = some (.result s)) ↔
    i = (system (numIx ρ) 0 e).2.length ∨ i = (system (numIx ρ) 0 e).2.length + 1 := by
  obtain ⟨cs, k, m, -, -, hr, -⟩ := valueCons_rows (Bool.not_eq_true' _ |>.mp (Bool.and_eq_true_iff.mp h).1)
  have ho : requestOrigins ρ e (some v) = guardOrigins e ++ [.result .atMost, .result .atLeast] := by
    show origins ρ e v = _
    unfold origins; rw [hr]; rfl
  have hl : (guardOrigins e).length = (system (numIx ρ) 0 e).2.length := guardOrigins_length
  rw [ho, ← hl]
  constructor
  · rintro ⟨s, hs⟩
    by_cases hi : i < (guardOrigins e).length
    · rw [List.getElem?_append_left hi] at hs
      obtain ⟨_, _, h', -⟩ := guard_origin _ (List.mem_of_getElem? hs); cases h'
    · have := (List.getElem?_eq_some_iff.mp hs).1
      rw [List.length_append] at this
      have : i < (guardOrigins e).length + 2 := this
      omega
  · rintro (rfl | rfl)
    · exact ⟨.atMost, by rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl⟩
    · exact ⟨.atLeast, by rw [List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]; rfl⟩

/-- The value is shown where one of its rows is taken. -/
theorem value_taken (h : valueSumOk ρ e v ls = true) : (shown ρ e v ls).value = true ↔
    taken ls (system (numIx ρ) 0 e).2.length = true ∨ taken ls ((system (numIx ρ) 0 e).2.length + 1) = true := by
  constructor
  · intro hs
    obtain ⟨s, hs⟩ := gather_from.2 hs
    obtain ⟨i, hi, ho⟩ := List.mem_filterMap.mp hs
    rcases (value_origin h).mp ⟨s, ho⟩ with rfl | rfl
    · exact .inl (mem_guards.mp hi)
    · exact .inr (mem_guards.mp hi)
  · intro hs
    have : ∃ i, taken ls i = true ∧ ∃ s, (requestOrigins ρ e (some v))[i]? = some (.result s) :=
      hs.elim (fun ht => ⟨_, ht, (value_origin h).mpr (.inl rfl)⟩) fun ht => ⟨_, ht, (value_origin h).mpr (.inr rfl)⟩
    obtain ⟨i, hi, s, ho⟩ := this
    exact gather_has (List.mem_filterMap.mpr ⟨i, mem_guards.mpr hi, ho⟩)

/-- **The value isn't shown exactly where both its multipliers are 0.** -/
theorem value_iff (h : valueSumOk ρ e v ls = true) : (shown ρ e v ls).value = false ↔ scope ρ e ls = .every := by
  rw [← Bool.not_eq_true, value_taken h]
  unfold scope
  dsimp only
  cases taken ls (system (numIx ρ) 0 e).2.length <;> cases taken ls ((system (numIx ρ) 0 e).2.length + 1) <;> simp

/-- **As soon as the query has a result, the value is shown**, for every accepted list. -/
theorem value_needed (h : valueSumOk ρ e v ls = true) {v' : Val a} (hv : Total v') (hd : Derives ρ e v') : (shown ρ e v ls).value = true := by
  cases hs : (shown ρ e v ls).value with
  | true => rfl
  | false =>
    have hn : Apart ρ e ls := fun h' => by rw [(value_taken h).mpr (.inl h'.1)] at hs; cases hs
    have := original_scope h hn
    rw [(value_iff h).mp hs] at this
    exact absurd hd (this v' hv)

/-! ## The numbers -/

/-- **Guard `j` of the shorter term is the `j`-th that is shown.** -/
theorem places_shown : places (shown ρ e v ls).holds e = (shown ρ e v ls).guards :=
  M126Order.rises_ext placesFrom_rises gather_rises fun _ => mem_placesFrom.trans
    ⟨fun ⟨_, _, h⟩ => of_decide_eq_true h, fun h => ⟨Nat.zero_le _, by rw [Nat.zero_add]; exact shown_bound h, decide_eq_true h⟩⟩

/-- **Each multiplier has come with its row**: row `j` of what is still asked is a row of the original request, with the same coefficients and constant, from the same guard or the value, and it has that row's multiplier. -/
theorem rest_row (h : valueSumOk ρ e v ls = true) {j : Nat} {t' : Origin × M23Round.Row} (ht : (tagged ρ (shorter ρ e v ls) (if (shown ρ e v ls).value then some v else none))[j]? = some t') :
    ∃ (i : Nat) (t : Origin × M23Round.Row), (tagged ρ e (some v))[i]? = some t ∧ t'.2 = t.2 ∧ back (shown ρ e v ls).guards t'.1 = some t.1 ∧ (rest ρ e v ls)[j]? = ls[i]? := by
  have hl := lookup_of (M140Shown.tagged_shown (v? := some v) (value := (shown ρ e v ls).value) (clear_shown h) (ρ := ρ)) j
  rw [show (tagged ρ (drop (shown ρ e v ls).holds e) (if (shown ρ e v ls).value then some v else none))[j]? = some t' from ht] at hl
  obtain ⟨t, hb, he⟩ : ∃ t : Origin × M23Round.Row, _ ∧ (some t.1, t.2) = _ := Option.map_eq_some_iff.mp hl.symm
  obtain ⟨i, hi, hti⟩ := Option.bind_eq_some_iff.mp hb
  refine ⟨i, t, hti, (congrArg Prod.snd he).symm, ?_, ?_⟩
  · rw [← places_shown]; exact (congrArg Prod.fst he).symm
  · unfold rest
    rw [keepFrom_at, accepted_length h, ← rows_count]
    have hi : (placesFrom (stays ρ e v ls) 0 (tagged ρ e (some v)).length)[j]? = some i := hi
    rw [hi]; rfl

/-! ## Rows of the value that undo each other -/

/-- The list without them, and without those of a guard's equation. -/
def settle (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (ls : List Int) : List Int := net (valueSystem ρ e v).2 ls

/-- **It is accepted too.** -/
theorem settle_ok (h : valueSumOk ρ e v ls = true) : valueSumOk ρ e v (settle ρ e v ls) = true := by
  have h' := Bool.and_eq_true_iff.mp h
  obtain ⟨q, hq⟩ := combine_none h'.2
  exact Bool.and_eq_true_iff.mpr ⟨h'.1, (sumOk_same (hq.trans (combine_net hq).symm)).symm.trans h'.2⟩

/-- **Then at most one row of the value is taken.** -/
theorem settle_apart (h : valueSumOk ρ e v ls = true) : Apart ρ e (settle ρ e v ls) := by
  obtain ⟨cs, k, m, -, -, hr, -⟩ := valueCons_rows (Bool.not_eq_true' _ |>.mp (Bool.and_eq_true_iff.mp h).1)
  have hs : (valueSystem ρ e v).2 = (system (numIx ρ) 0 e).2 ++ [⟨0, cs, k - m⟩, ⟨0, cs.map (-·), m - k⟩] := congrArg (_ ++ ·) hr
  have hf : facing (valueSystem ρ e v).2 (system (numIx ρ) 0 e).2.length = true := by
    unfold facing
    rw [hs, List.getElem?_append_right (Nat.le_refl _), List.getElem?_append_right (Nat.le_add_right ..), Nat.sub_self, Nat.add_sub_cancel_left]
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl, decide_eq_true (by show (m : Int) - k = -(k - m); omega)⟩
  have hl : (valueSystem ρ e v).2.length - 1 = (system (numIx ρ) 0 e).2.length + 1 := by rw [hs, List.length_append]; rfl
  unfold Apart settle net
  rw [hl, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ite_eq_left hf]
  exact cancelAt_apart

/-- **A sum never excludes one value alone**: it excludes all on one side of it as well. -/
theorem one_side (h : valueSumOk ρ e v ls = true) : Scope.Means ρ e v .upTo ∨ Scope.Means ρ e v .from := by
  have := original_scope (settle_ok h) (settle_apart h)
  cases hs : scope ρ e (settle ρ e v ls) <;> rw [hs] at this
  · exact .inl fun hv _ _ _ => this _ hv
  · exact .inl this
  · exact .inr this

/-- **So a value between two results has no such evidence**, whether it is a result or not. -/
theorem between_none {v₁ v₂ : Val a} {m m₁ m₂ : Nat} (hm : v.num? = some m) (h₁ : v₁.num? = some m₁) (h₂ : v₂.num? = some m₂) (hl : m₁ ≤ m) (hr : m ≤ m₂)
    (t₁ : Total v₁) (t₂ : Total v₂) (d₁ : Derives ρ e v₁) (d₂ : Derives ρ e v₂) (ls : List Int) : valueSumOk ρ e v ls = false :=
  Bool.eq_false_iff.mpr fun h => (one_side h).elim (fun s => s t₁ hm h₁ hl d₁) fun s => s t₂ hm h₂ hr d₂

/-! ## The original first -/

/-- The shown guards and value, the multipliers of the rows that stay, and what they exclude. -/
structure Explained where
  shown : Support
  multipliers : List Int
  scope : Scope
  deriving DecidableEq, Repr

/-- **The original list is checked before anything is left out.** A refusal is step M15's. -/
def explain (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (ls : List Int) : Except M15Sum.Refusal Explained := match M15Sum.why? ρ e v ls with
  | some r => .error r
  | none => let ls := settle ρ e v ls; .ok ⟨shown ρ e v ls, rest ρ e v ls, scope ρ e ls⟩

/-- **An explanation is right.** The rule accepts the multipliers for the term with the shown guards. What the scope says is excluded there, on the original, and with any other guards beside the shown ones. The value isn't
shown exactly where every value is excluded. -/
theorem explain_ok {x : Explained} (h : explain ρ e v ls = .ok x) : accepts ρ (drop x.shown.holds e) v x.shown.value x.multipliers = true ∧ x.scope.Means ρ (drop x.shown.holds e) v ∧
    x.scope.Means ρ e v ∧ (∀ w, x.scope.Means ρ (others x.shown w e) v) ∧ (x.shown.value = false ↔ x.scope = .every) := by
  unfold explain at h
  split at h
  · cases h
  · rename_i hc
    have hc := M15Sum.why?_none.mp hc
    have hs := settle_ok hc
    cases h
    exact ⟨shorter_check hs, shorter_scope hs (settle_apart hc), original_scope hs (settle_apart hc), others_scope hs (settle_apart hc), value_iff hs⟩

end Request

end Cleap.Bridge.M158Value
