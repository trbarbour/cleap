import Cleap.Bridge.M7Least
import Cleap.Category
library_module bridge

/-!
# Cleap.Bridge.M7Fixed: a value that fixes one of several private numbers (step M7.1)

doc/TASK-M7.md X1, X9. In `let a := free; let b := free; guards; a + a` the result reads one private
number, with a coefficient, and not the other. A requested value fixes `a` (`SumOne.onePoint`), or has no
preimage. The preimages are then a line without an upper end, `b` from 0 on, and the guards are read on it
by step M7.2's search, with `a` replaced by its number: each guard has one unknown left, so the search ends
with the least `b` or with the guard that excludes the value.

* `fixed?`: the reading of a value; `fixed?_fixes`, `fixed?_below`, `fixed?_offGrid`: what it says of
  every result.
* `clashAt?`, `clashAt?_excl`: the guards clash with the number in place, so the value is excluded.
* `leastAt?`: the proposal of a member, checked elsewhere.
-/

namespace Cleap.Bridge.LeastPoint

open Cleap.Source (Ctx Ty Tm Var Val Env Total Derives)
open Cleap.Bridge.AbsRules (leadAtoms leadAtoms_holds)
open Cleap.Bridge.SumFibre (numIx sumIx ixs sumIx_ixs sumView? sumView?_sound afterLead afterLead_derives)
open Cleap.Bridge.SumOne (OneRead oneOf onePoint onePoint_iff)

/-- **The result's equation**: its coefficients at the private numbers, and its public part. -/
def equation (pub : Nat → Int) : Nat → {Δ : Ctx} → {c : Ty} → Tm Δ c → Option (List Int × Int)
  | n, _, _, .let_ (a := .nat) .free body => equation pub (n + 1) body
  | n, _, _, e => (sumView? (afterLead e)).map fun d => (coefs n (ixs d.ts), pubSum n pub (ixs d.ts) + d.k)

/-- **A result gives a solution of the system and of the equation**. -/
theorem equation_sol {Γ : Ctx} {ρ : Env Γ} : ∀ {n : Nat} {Δ : Ctx} {σ : Env Δ} {c : Ty} {e : Tm Δ c}
    {v : Val c} {cs : List Int} {k : Int}, Under n σ ρ → Total v → Derives σ e v →
      equation (numIx ρ) n e = some (cs, k) →
      ∃ (y : List Nat) (m : Nat), y.length = (system (numIx ρ) n e).1 ∧
        Sol (system (numIx ρ) n e).2 y ∧ cs.length = y.length ∧ v.num? = some m ∧ dot cs y + k = m := by
  intro n Δ σ c e
  fun_induction system (numIx ρ) n e with
  | case1 n Δ c body ih =>
    intro v cs k h hv hd he
    obtain ⟨u, -, hd⟩ := Derives.let_iff.mp hd
    exact ih (h.cons u) hv hd he
  | case2 n Δ c e hne =>
    intro v cs k h hv hd he
    have he : (sumView? (afterLead e)).map (fun d => (coefs n (ixs d.ts),
        pubSum n (numIx ρ) (ixs d.ts) + d.k)) = some (cs, k) := by
      unfold equation at he
      split at he
      · exact (hne _ rfl).elim
      · exact he
    obtain ⟨d, hd', hc⟩ := Option.map_eq_some_iff.mp he
    cases hc
    obtain ⟨s, m, h1, h2, h3⟩ := sumView?_sound _ v d hd' hv (afterLead_derives hv hd)
    have hs := sumIx_split h (ixs d.ts)
    rw [sumIx_ixs h1] at hs
    exact ⟨nums n σ, m, h.length, atomsCons_holds h (leadAtoms_holds hv hd),
      (coefs_length n _).trans h.length.symm, h2, by omega⟩

theorem equation_length {pub : Nat → Int} {n : Nat} {Δ : Ctx} {c : Ty} {e : Tm Δ c} {cs : List Int} {k : Int} :
    equation pub n e = some (cs, k) → cs.length = (system pub n e).1 := by
  fun_induction system pub n e with
  | case1 _ _ _ _ ih => exact ih
  | case2 n _ _ e hne =>
    intro h
    unfold equation at h
    split at h
    · exact (hne _ rfl).elim
    · obtain ⟨d, -, hd⟩ := Option.map_eq_some_iff.mp h
      cases hd; exact coefs_length n _

/-- The one nonzero coefficient of a list, with its position. -/
def single? : List Int → Option (Nat × Int)
  | [] => none
  | c :: cs =>
    if c = 0 then (single? cs).map fun p => (p.1 + 1, p.2)
    else if cs.all (fun d => decide (d = 0)) then some (0, c) else none

theorem dot_allZero : ∀ {cs : List Int} {y : List Nat}, cs.all (fun d => decide (d = 0)) = true → dot cs y = 0
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | c :: cs, x :: y, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [dot, h.1, dot_allZero h.2]; omega

theorem single?_dot : ∀ {cs : List Int} {i : Nat} {c : Int} {y : List Nat}, single? cs = some (i, c) →
    cs.length = y.length → dot cs y = c * at0 y i
  | [], _, _, _, h, _ => nomatch h
  | d :: cs, i, c, x :: y, h, hl => by
    unfold single? at h
    split at h
    · rename_i hz
      obtain ⟨⟨j, c'⟩, hj, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      simp only [dot, hz, single?_dot hj (Nat.succ.inj hl), at0]; omega
    · split at h
      · rename_i ha
        cases h
        simp only [dot, dot_allZero ha, at0]; omega
      · cases h

/-- What the reader says of a value: the position of the private number it fixes (from the innermost
binder), and the reading of step M7.1. -/
def fixed? {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) (v : Val c) : Nat × OneRead :=
  match equation (numIx ρ) 0 e, v.num? with
  | some (cs, k), some n =>
    match single? cs with
    | some (i, c) => if 0 < c ∧ 0 ≤ k then (i, oneOf c k n) else (0, .unreadable)
    | none => (0, .unreadable)
  | _, _ => (0, .unreadable)

theorem fixed?_view {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {v : Val c}
    (h : (fixed? ρ e v).2 ≠ .unreadable) :
    ∃ cs k n i a, equation (numIx ρ) 0 e = some (cs, k) ∧ v.num? = some n ∧ single? cs = some (i, a) ∧
      0 < a ∧ 0 ≤ k ∧ fixed? ρ e v = (i, oneOf a k n) := by
  unfold fixed? at h ⊢
  split at h
  · rename_i cs k n he hn
    split at h
    · rename_i i a hs
      split at h
      · rename_i hc; exact ⟨cs, k, n, i, a, he, hn, hs, hc.1, hc.2, ite_eq_left hc⟩
      · exact absurd rfl h
    · exact absurd rfl h
  · exact absurd rfl h

/-- **What the reading says of a result**: it gives a solution of the system, with `a · x + k` its number for
the private number `x` that is read. -/
theorem fixed?_sol {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {cs : List Int} {k a : Int} {i : Nat}
    (he : equation (numIx ρ) 0 e = some (cs, k)) (hs : single? cs = some (i, a)) {w : Val c} (hw : Total w)
    (hd : Derives ρ e w) : ∃ (y : List Nat) (m : Nat), y.length = (system (numIx ρ) 0 e).1 ∧
      Sol (system (numIx ρ) 0 e).2 y ∧ w.num? = some m ∧ a * at0 y i + k = m := by
  obtain ⟨y, m, h1, h2, h3, h4, h5⟩ := equation_sol (Under.zero ρ) hw hd he
  exact ⟨y, m, h1, h2, h4, by rw [← single?_dot hs h3]; exact h5⟩

/-- **The value fixes the number**: every solution that gives it has it there. -/
theorem fixed?_fixes {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {v : Val c} {i a : Nat}
    (h : fixed? ρ e v = (i, .point a)) (hv : Total v) (hd : Derives ρ e v) :
    ∃ y : List Nat, y.length = (system (numIx ρ) 0 e).1 ∧ Sol (system (numIx ρ) 0 e).2 y ∧ at0 y i = a := by
  obtain ⟨cs, k, n, j, b, h1, h2, h3, h4, -, h6⟩ := fixed?_view (by rw [h]; exact nofun)
  obtain ⟨y, m, hl, hy, hm, he⟩ := fixed?_sol h1 h3 hv hd
  rw [h2] at hm; cases hm
  rw [h] at h6
  have hj : i = j := congrArg Prod.fst h6
  have h6 : OneRead.point a = oneOf b k n := congrArg Prod.snd h6
  subst hj
  unfold oneOf at h6
  rw [(onePoint_iff h4).mpr he] at h6
  cases h6
  exact ⟨y, hl, hy, rfl⟩

theorem fixed?_below {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {v : Val c} {i l : Nat}
    (h : fixed? ρ e v = (i, .below l)) :
    (∀ n, v.num? = some n → n < l) ∧ ∀ w, Total w → Derives ρ e w → ∃ m, w.num? = some m ∧ l ≤ m := by
  obtain ⟨cs, k, n, j, b, h1, h2, h3, h4, h5, h6⟩ := fixed?_view (by rw [h]; exact nofun)
  rw [h] at h6
  have h6 : OneRead.below l = oneOf b k n := congrArg Prod.snd h6
  unfold oneOf at h6
  split at h6
  · cases h6
  · split at h6
    · cases h6
      refine ⟨fun n' hn => ?_, fun w hw hd => ?_⟩
      · rw [h2] at hn; cases hn; omega
      · obtain ⟨y, m, -, -, hm, he⟩ := fixed?_sol h1 h3 hw hd
        have := Int.mul_nonneg (Int.le_of_lt h4) (Int.natCast_nonneg (at0 y j))
        exact ⟨m, hm, by omega⟩
    · cases h6

theorem fixed?_offGrid {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {v : Val c} {i l st : Nat}
    (h : fixed? ρ e v = (i, .offGrid l st)) :
    (∀ n, v.num? = some n → ∀ j : Nat, n ≠ l + st * j) ∧
      ∀ w, Total w → Derives ρ e w → ∃ j, w.num? = some (l + st * j) := by
  obtain ⟨cs, k, n, p, b, h1, h2, h3, h4, h5, h6⟩ := fixed?_view (by rw [h]; exact nofun)
  rw [h] at h6
  have h6 : OneRead.offGrid l st = oneOf b k n := congrArg Prod.snd h6
  unfold oneOf at h6
  split at h6
  · cases h6
  · rename_i hno
    split at h6
    · cases h6
    · cases h6
      have hl : (k.toNat : Int) = k := Int.toNat_of_nonneg h5
      have hst : (b.toNat : Int) = b := Int.toNat_of_nonneg (Int.le_of_lt h4)
      refine ⟨fun n' hn j hj => ?_, fun w hw hd => ?_⟩
      · rw [h2] at hn; cases hn
        have he : b * j + k = n := by
          rw [hj, Int.natCast_add, Int.natCast_mul, hl, hst]; omega
        rw [(onePoint_iff h4).mpr he] at hno
        cases hno
      · obtain ⟨y, m, -, -, hm, he⟩ := fixed?_sol h1 h3 hw hd
        refine ⟨at0 y p, hm.trans (congrArg some ?_)⟩
        apply Int.ofNat.inj
        show (m : Int) = ((_ + _ * at0 y p : Nat) : Int)
        rw [Int.natCast_add, Int.natCast_mul, hl, hst]; omega

/-! ## The guards with the number in place -/

/-- The coefficient at a position. -/
def cAt : List Int → Nat → Int
  | c :: _, 0 => c
  | _ :: cs, i + 1 => cAt cs i
  | [], _ => 0

/-- **A constraint with one unknown replaced by its number**. -/
def Con.fix (i a : Nat) (c : Con) : Con := ⟨c.guard, addAt i (-cAt c.cs i) c.cs, c.k + cAt c.cs i * a⟩

theorem cAt_ge : ∀ {cs : List Int} {i : Nat}, cs.length ≤ i → cAt cs i = 0
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: _, i + 1, h => cAt_ge (cs := _) (i := i) (Nat.le_of_succ_le_succ h)

theorem Con.fix_holds {i a : Nat} {c : Con} {y : List Nat} (hl : c.cs.length = y.length)
    (hy : at0 y i = a) (h : c.holds y = true) : (c.fix i a).holds y = true := by
  simp only [Con.holds, Con.fix, decide_eq_true_eq, dot_addAt _ _ _ _ hl] at h ⊢
  split
  · rw [hy, Int.neg_mul]; omega
  · rename_i hi
    rw [cAt_ge (Nat.le_of_not_lt hi)]; omega

theorem atomsCons_length {n : Nat} {pub : Nat → Int} {Δ : Ctx} :
    ∀ {g : Nat} {as : List (AbsRules.Atom Δ)}, ∀ c ∈ atomsCons n pub g as, c.cs.length = n
  | _, a :: as, c, hc => by
    rcases List.mem_append.mp hc with hc | hc
    · unfold atomCons at hc
      split at hc <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      · subst hc; exact coefs_length n _
      · rcases hc with rfl | rfl
        · exact coefs_length n _
        · exact List.length_map _ |>.trans (coefs_length n _)
    · exact atomsCons_length c hc

theorem system_length {pub : Nat → Int} {n : Nat} {Δ : Ctx} {c : Ty} {e : Tm Δ c} :
    ∀ g ∈ (system pub n e).2, g.cs.length = (system pub n e).1 := by
  fun_induction system pub n e with
  | case1 _ _ _ _ ih => exact ih
  | case2 => exact atomsCons_length

/-- A number put at a position. -/
def setAt : Nat → Nat → List Nat → List Nat
  | 0, a, _ :: xs => a :: xs
  | i + 1, a, x :: xs => x :: setAt i a xs
  | _, _, [] => []

/-- **The search with the number in place**: from zero for the others. -/
def solveAt {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) (i a : Nat) : Res :=
  let s := system (numIx ρ) 0 e
  solve (inClass (s.2.map (Con.fix i a))) fuel (List.replicate s.1 0)

/-- **The refutation at a value**: the guard that can't be met and the numbers reached, outermost binder
first, with the fixed one in its place. -/
def clashAt? {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) (v : Val c) : Option (Nat × List Nat) :=
  match fixed? ρ e v with
  | (i, .point a) => match solveAt ρ e i a with
    | .clash g x => some (g, (setAt i a x).reverse)
    | _ => none
  | _ => none

/-- **The proposal of a member**: the fixed number, and the least numbers for the others. -/
def leastAt? {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) (v : Val c) : Option (List Nat) :=
  match fixed? ρ e v with
  | (i, .point a) => match solveAt ρ e i a with
    | .least x => some (setAt i a x).reverse
    | _ => none
  | _ => none

/-- **H1, exclusion**: a clash with the number in place excludes the value. -/
theorem clashAt?_excl {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {v : Val c} {p : Nat × List Nat}
    (h : clashAt? ρ e v = some p) (hv : Total v) : ¬ Derives ρ e v := by
  intro hd
  unfold clashAt? at h
  split at h
  · rename_i i a hf
    split at h
    · rename_i g x hs
      obtain ⟨y, hl, hy, ha⟩ := fixed?_fixes hf hv hd
      refine (solve_spec (inClass_ok _) (inClass_sol (gs := (system (numIx ρ) 0 e).2.map (Con.fix i a))
        fun c hc => ?_) (hl ▸ LE.zeros y)).1 g x hs
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      exact Con.fix_holds ((system_length c' hc').trans hl.symm) ha (hy c' hc')
    · cases h
  · cases h

end Cleap.Bridge.LeastPoint
