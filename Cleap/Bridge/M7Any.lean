import Cleap.Bridge.M6Member
import Cleap.Bridge.M7Fixed
import Cleap.Bridge.M9Cases

/-!
# Cleap.Bridge.M7Any: any witness, where a guard relates the private numbers (step M7.2)

doc/TASK-M7.md X3, X5, X6, H2. A request for any result asks for one checked witness. The laws of steps
R4 and M5 take each private number at its own lower endpoint, so they need guards that read one number
each. Where a guard relates them, the least numbers that satisfy the guards are proposed
(`LeastPoint.leastOf`) and then checked at the numbers, as a member is.

* `valueAt?`, `valueAt?_sound`: the check. Every leading guard is evaluated at the numbers, and the
  result. No fact about the proposal is a premise.
* `least_decides` (H2): at a total input, where every guard pushes up at most one private number, the
  result is a sum and the search ends, there is a witness or a clash of the guards.
* `source`: the laws of steps R4 and M5 where they apply, else the least numbers; where those fail, the least
  numbers of the guards that are differences (step M8.2), then the shares of a guard that pushes up two (M8.3),
  a trial of some of them where they are too many (M10.2), and one for a guard that pushes up three or more (M11.2).
* `why?` (X5): why a request for any result has no answer.
* `leftOut?` (step M9.4): a rule that the table leaves out and that would answer, named only after it was run.
-/

namespace Cleap.Bridge.AnyWitness

open Cleap.Source (Ctx Ty Tm Var Val Env Total Derives linVal)
open Cleap.Bridge.AbsRules (Atom leadAtoms)
open Cleap.Bridge.NegTable (EnvTotal Inp Reaches WitnessSource GenWitness)
open Cleap.Bridge.SumFibre (afterLead numIx ixs sumIx_ixs sumView? sumView?_sound num?_inj)
open Cleap.Bridge.SumOne (oneOf onePoint_iff)
open Cleap.Bridge.WitnessLaw (sumVal sumVal_derives sumVal_total isSum linVal_total)
open Cleap.Bridge.ValueAnswer (atomTrue atomTrue_iff bodyOk reachOk reachOk_sound firstNot?)
open Cleap.Bridge.LeastPoint

/-! ## The check -/

/-- **The result at proposed numbers**, outermost binder first: the unknowns bound, every leading guard
true, and the result evaluated. -/
def valueAt? : (us : List Nat) → {Γ : Ctx} → {c : Ty} → Env Γ → Tm Γ c → Option (Val c)
  | [], _, _, ρ, e => if (leadAtoms e).all (atomTrue ρ) then sumVal ρ (afterLead e) else none
  | u :: us, _, _, ρ, .let_ (a := .nat) .free body => valueAt? us (.cons (.ofNat u) ρ) body
  | _ :: _, _, _, _, _ => none

/-- **What is evaluated is a result**, whatever numbers were proposed. -/
theorem valueAt?_sound {us : List Nat} {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} :
    ∀ {v : Val c}, valueAt? us ρ e = some v → Total v ∧ Reaches us ρ e v := by
  fun_induction valueAt? us ρ e with
  | case1 =>
    rename_i h
    intro v hv
    refine ⟨(sumVal_derives hv).1, reachOk_sound (us := []) ?_⟩
    simp only [reachOk, bodyOk, h, hv, decide_true, Bool.and_self]
  | case2 => exact fun h => nomatch h
  | case3 _ _ _ _ ih => exact ih
  | case4 => exact fun h => nomatch h

/-! ### The same check in binary (step M50A) -/

open Cleap.Bridge.M50Numbers

/-- **The same result, and the same refusals**, on every term and for every list of numbers. -/
theorem valueAt?_numbers : ∀ {us : List Nat} {Γ : Ctx} {ρ : Env Γ} {ns : Nums Γ} {e : Tm Γ .nat}, Reads ρ ns →
    valueAt? us ρ e = (numberAt? us ns e).map Val.ofNat := by
  intro us Γ ρ ns e h
  fun_induction numberAt? us ns e with
  | case1 _ _ hg => rw [valueAt?, Cleap.Bridge.ValueAnswer.atomTrue_numbers h, ite_eq_left hg]; exact sumVal_eq h _
  | case2 _ _ hg => rw [valueAt?, Cleap.Bridge.ValueAnswer.atomTrue_numbers h, ite_eq_right hg]; rfl
  | case3 u _ _ _ ih => rw [valueAt?]; exact ih (h.number u)
  | case4 _ _ _ _ hne =>
    rw [valueAt?]
    · rfl
    · exact hne

/-- **The result at proposed numbers, in binary** where it is a number. -/
def valueBin (us : List Nat) {Γ : Ctx} (ρ : Env Γ) : {c : Ty} → Tm Γ c → Option (Val c)
  | .nat, e => (numberAt? us (read ρ) e).map Val.ofNat
  | _, e => valueAt? us ρ e

theorem valueBin_eq {us : List Nat} {Γ : Ctx} {ρ : Env Γ} {c : Ty} {e : Tm Γ c} : valueBin us ρ e = valueAt? us ρ e := by
  cases c with
  | nat => exact (valueAt?_numbers (reads_read ρ)).symm
  | _ => rfl

theorem valueBin_sound {us : List Nat} {Γ : Ctx} {ρ : Env Γ} {c : Ty} {e : Tm Γ c} {v : Val c} (h : valueBin us ρ e = some v) :
    Total v ∧ Reaches us ρ e v := valueAt?_sound (valueBin_eq ▸ h)

/-! ## Completeness in the class (H2) -/

/-- Whether the result under the private numbers and the leading atoms is a sum. -/
def sumBody : {Δ : Ctx} → {c : Ty} → Tm Δ c → Bool
  | _, _, .let_ (a := .nat) .free body => sumBody body
  | _, _, e => isSum (afterLead e)

/-- **Constraints that hold make the atom hold**, at a total environment. -/
theorem holds_of_atomCons {n : Nat} {Γ Δ : Ctx} {σ : Env Δ} {ρ : Env Γ} (h : Under n σ ρ)
    (hσ : EnvTotal σ) {g : Nat} {a : Atom Δ} (ha : Sol (atomCons n (numIx ρ) g a) (nums n σ)) :
    a.Holds σ := by
  obtain ⟨s, hs⟩ := linVal_total hσ a.ts
  have he := sumIx_split h (ixs a.ts)
  rw [sumIx_ixs hs] at he
  unfold Atom.Holds Atom.tm
  refine Derives.atom_one_iff.mpr ⟨s, hs, ?_⟩
  unfold atomCons at ha
  cases hr : a.rel with
  | le =>
    rw [hr] at ha
    have h1 := ha _ (.head _)
    simp only [Con.holds, decide_eq_true_eq] at h1
    exact decide_eq_true (p := s + a.k ≤ 0) (by omega)
  | eq =>
    rw [hr] at ha
    have h1 := ha _ (.head _)
    have h2 := ha _ (.tail _ (.head _))
    simp only [Con.holds, decide_eq_true_eq, dot_neg] at h1 h2
    exact decide_eq_true (p := s + a.k = 0) (by omega)

theorem holds_of_atomsCons {n : Nat} {Γ Δ : Ctx} {σ : Env Δ} {ρ : Env Γ} (h : Under n σ ρ)
    (hσ : EnvTotal σ) : ∀ {g : Nat} {as : List (Atom Δ)},
      Sol (atomsCons n (numIx ρ) g as) (nums n σ) → ∀ a ∈ as, a.Holds σ
  | _, a :: as, ha, b, hb => by
    cases hb with
    | head => exact holds_of_atomCons h hσ fun c hc => ha c (List.mem_append_left _ hc)
    | tail _ hb => exact holds_of_atomsCons h hσ (fun c hc => ha c (List.mem_append_right _ hc)) b hb

theorem system_ge (pub : Nat → Int) (n : Nat) {Δ : Ctx} {c : Ty} (e : Tm Δ c) : n ≤ (system pub n e).1 := by
  fun_induction system pub n e with
  | case1 _ _ _ _ ih => exact Nat.le_of_succ_le ih
  | case2 => exact Nat.le_refl _

/-- **A solution of the system evaluates to a result**, the number that the equation gives. -/
theorem valueAt?_of_sol {Γ : Ctx} {ρ : Env Γ} : ∀ {n : Nat} {Δ : Ctx} {c : Ty} {e : Tm Δ c}
    {σ : Env Δ} {us : List Nat}, Under n σ ρ → EnvTotal σ → sumBody e = true →
      us.length + n = (system (numIx ρ) n e).1 →
      Sol (system (numIx ρ) n e).2 (us.reverse ++ nums n σ) → ∃ v, valueAt? us σ e = some v ∧
        ∀ cs k, equation (numIx ρ) n e = some (cs, k) →
          ∃ m : Nat, v.num? = some m ∧ dot cs (us.reverse ++ nums n σ) + k = m := by
  intro n Δ c e
  fun_induction system (numIx ρ) n e with
  | case1 n Δ c body ih =>
    intro σ us h hσ hb hl hs
    cases us with
    | nil =>
      exfalso
      have := system_ge (numIx ρ) (n + 1) body
      rw [← hl] at this
      simp only [List.length_nil, Nat.zero_add] at this
      omega
    | cons u us =>
      have hn : nums (n + 1) (.cons (Val.ofNat u) σ) = u :: nums n σ := by
        show (Val.ofNat u).num?.getD 0 :: _ = _
        rw [PairSound.num?_ofNat]; rfl
      rw [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at hs ⊢
      rw [← hn]
      refine ih (σ := .cons (.ofNat u) σ) (us := us) (h.cons _) ⟨Total.ofNat u, hσ⟩ hb ?_ ?_
      · rw [← hl, List.length_cons]; omega
      · rw [hn]; exact hs
  | case2 n Δ c e hne =>
    intro σ us h hσ hb hl hs
    have hu : us = [] := List.length_eq_zero_iff.mp (by omega)
    subst hu
    have hb : isSum (afterLead e) = true := by
      unfold sumBody at hb
      split at hb
      · exact (hne _ rfl).elim
      · exact hb
    obtain ⟨w, hw⟩ := sumVal_total hσ hb
    have hall : (leadAtoms e).all (atomTrue σ) = true :=
      List.all_eq_true.mpr fun a ha => atomTrue_iff.mpr (holds_of_atomsCons h hσ hs a ha)
    refine ⟨w, by unfold valueAt?; rw [hall]; exact hw, fun cs k he => ?_⟩
    have he : (sumView? (afterLead e)).map (fun d => (coefs n (ixs d.ts),
        pubSum n (numIx ρ) (ixs d.ts) + d.k)) = some (cs, k) := by
      unfold equation at he
      split at he
      · exact (hne _ rfl).elim
      · exact he
    obtain ⟨d, hd, hc⟩ := Option.map_eq_some_iff.mp he
    cases hc
    obtain ⟨s, m, h1, h2, h3⟩ := sumView?_sound _ w d hd (sumVal_derives hw).1 (sumVal_derives hw).2
    have hs := sumIx_split h (ixs d.ts)
    rw [sumIx_ixs h1] at hs
    exact ⟨m, h2, by show dot _ (nums n σ) + _ = _; omega⟩

theorem lift_length : ∀ {s : Int} {cs : List Int} {xs xs' : List Nat}, lift s cs xs = some xs' →
    xs'.length = xs.length
  | _, [], _, _, h => nomatch h
  | _, _ :: _, [], _, h => nomatch h
  | s, c :: cs, x :: xs, xs', h => by
    unfold lift at h
    split at h
    · cases h; rfl
    · obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.mp h
      exact congrArg (· + 1) (lift_length hy)

theorem solve_length {gs : List Con} : ∀ {n : Nat} {x x' : List Nat}, solve gs n x = .least x' →
    x'.length = x.length
  | 0, _, _, h => nomatch h
  | n + 1, x, x', h => by
    unfold solve at h
    split at h
    · cases h; rfl
    · split at h
      · rename_i hl; rw [solve_length h, lift_length hl]
      · cases h

/-- **H2, one of the two**: at a total input, with every constraint in the class and a sum for the result,
a search that ends has found a result or a clash. -/
theorem least_decides {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} (hρ : EnvTotal ρ)
    (hc : (system (numIx ρ) 0 e).2.all (fun c => oneNeg c.cs) = true) (hb : sumBody e = true)
    (hf : solveOf ρ e ≠ .climbing) :
    (∃ us v, leastOf ρ e = some us ∧ valueAt? us ρ e = some v) ∨ ∃ p, clash? ρ e = some p := by
  have hin : inClass (system (numIx ρ) 0 e).2 = (system (numIx ρ) 0 e).2 :=
    List.filter_eq_self.mpr (List.all_eq_true.mp hc)
  cases hs : solveOf ρ e with
  | climbing => exact absurd hs hf
  | clash g x => exact .inr ⟨(g, x.reverse), by simp only [clash?, hs]⟩
  | least x =>
    have hs' : solve (inClass (system (numIx ρ) 0 e).2) fuel
        (List.replicate (system (numIx ρ) 0 e).1 0) = .least x := hs
    have hl := solve_length hs'
    rw [List.length_replicate] at hl
    have hx := solve_least hs'
    rw [hin] at hx
    obtain ⟨v, hv, -⟩ := valueAt?_of_sol (us := x.reverse) (Under.zero ρ) hρ hb
      (by rw [List.length_reverse]; exact hl)
      (by
        have h0 : nums 0 ρ = [] := by cases ρ <;> rfl
        rw [List.reverse_reverse, h0, List.append_nil]; exact hx)
    exact .inl ⟨x.reverse, v, by simp only [leastOf, hs], hv⟩

/-! ## Completeness at a value that fixes one private number (H1) -/

theorem setAt_length : ∀ (i a : Nat) (xs : List Nat), (setAt i a xs).length = xs.length
  | 0, _, [] => rfl
  | 0, _, _ :: _ => rfl
  | _ + 1, _, [] => rfl
  | i + 1, a, _ :: xs => congrArg (· + 1) (setAt_length i a xs)

theorem dot_setAt : ∀ (cs : List Int) (i a : Nat) (xs : List Nat), cs.length = xs.length →
    dot cs (setAt i a xs) = dot cs xs + cAt cs i * (if i < xs.length then (a : Int) - at0 xs i else 0)
  | [], i, a, [], _ => by cases i <;> simp [dot, cAt]
  | c :: cs, 0, a, x :: xs, _ => by
    simp only [setAt, dot, cAt, at0, List.length_cons, Nat.zero_lt_succ, ite_true, Int.mul_sub]; omega
  | c :: cs, i + 1, a, x :: xs, h => by
    simp only [setAt, dot, cAt, at0, List.length_cons, Nat.add_lt_add_iff_right,
      dot_setAt cs i a xs (Nat.succ.inj h)]; omega

/-- A solution with the number in place is a solution once it is put there. -/
theorem fix_holds_back {i a : Nat} {c : Con} {x : List Nat} (hl : c.cs.length = x.length)
    (h : (c.fix i a).holds x = true) : c.holds (setAt i a x) = true := by
  simp only [Con.holds, Con.fix, decide_eq_true_eq, dot_addAt _ _ _ _ hl, dot_setAt _ _ _ _ hl, hl] at h ⊢
  by_cases hi : i < x.length
  · simp only [hi, ite_true, Int.neg_mul, Int.mul_sub] at h ⊢; omega
  · simp only [hi, ite_false] at h ⊢
    rw [cAt_ge (by omega)] at h; omega

theorem single?_lt : ∀ {cs : List Int} {i : Nat} {c : Int}, single? cs = some (i, c) → i < cs.length
  | [], _, _, h => nomatch h
  | d :: cs, i, c, h => by
    unfold single? at h
    split at h
    · obtain ⟨⟨j, c'⟩, hj, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      exact Nat.succ_lt_succ (single?_lt hj)
    · split at h
      · cases h; exact Nat.zero_lt_succ _
      · cases h

theorem at0_setAt : ∀ (i a : Nat) (xs : List Nat), i < xs.length → at0 (setAt i a xs) i = a
  | 0, _, _ :: _, _ => rfl
  | i + 1, a, _ :: xs, h => at0_setAt i a xs (Nat.lt_of_succ_lt_succ h)

/-- **H1, one of the two**: at a total input, where the value fixes a private number, every constraint left
is in the class and the search ends, the proposal checks as a member or the guards clash. -/
theorem fixed_decides {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {v : Val c} {i a : Nat} (hρ : EnvTotal ρ)
    (hb : sumBody e = true) (hx : fixed? ρ e v = (i, .point a))
    (hc : ((system (numIx ρ) 0 e).2.map (Con.fix i a)).all (fun c => oneNeg c.cs) = true)
    (hf : solveAt ρ e i a ≠ .climbing) :
    (∃ us, leastAt? ρ e v = some us ∧ valueAt? us ρ e = some v) ∨ ∃ p, clashAt? ρ e v = some p := by
  have hin : inClass ((system (numIx ρ) 0 e).2.map (Con.fix i a)) =
      (system (numIx ρ) 0 e).2.map (Con.fix i a) := List.filter_eq_self.mpr (List.all_eq_true.mp hc)
  cases hs : solveAt ρ e i a with
  | climbing => exact absurd hs hf
  | clash g x => exact .inr ⟨(g, (setAt i a x).reverse), by simp only [clashAt?, hx, hs]⟩
  | least x =>
    have hs' : solve (inClass ((system (numIx ρ) 0 e).2.map (Con.fix i a))) fuel
        (List.replicate (system (numIx ρ) 0 e).1 0) = .least x := hs
    have hl := solve_length hs'
    rw [List.length_replicate] at hl
    have hy := solve_least hs'
    rw [hin] at hy
    have hsol : Sol (system (numIx ρ) 0 e).2 (setAt i a x) := fun c' hc' =>
      fix_holds_back ((system_length c' hc').trans hl.symm) (hy _ (List.mem_map_of_mem hc'))
    have h0 : nums 0 ρ = [] := by cases ρ <;> rfl
    obtain ⟨w, hw, hq⟩ := valueAt?_of_sol (us := (setAt i a x).reverse) (Under.zero ρ) hρ hb
      (by rw [List.length_reverse, setAt_length]; exact hl)
      (by rw [List.reverse_reverse, h0, List.append_nil]; exact hsol)
    refine .inl ⟨(setAt i a x).reverse, by simp only [leastAt?, hx, hs], ?_⟩
    obtain ⟨cs, k, n, j, b, h1, h2, h3, h4, -, h6⟩ := fixed?_view (ρ := ρ) (e := e) (v := v)
      (by rw [hx]; exact nofun)
    rw [hx] at h6
    have hj : i = j := congrArg Prod.fst h6
    have h6 : SumOne.OneRead.point a = oneOf b k n := congrArg Prod.snd h6
    subst hj
    obtain ⟨m, hm, he⟩ := hq cs k h1
    rw [List.reverse_reverse, h0, List.append_nil] at he
    have hcl : cs.length = (system (numIx ρ) 0 e).1 := equation_length h1
    rw [single?_dot h3 (by rw [setAt_length, hl]; exact hcl),
      at0_setAt _ _ _ (by rw [hl, ← hcl]; exact single?_lt h3)] at he
    have hv : b * a + k = n := by
      unfold oneOf at h6
      split at h6
      · rename_i a' ha; cases h6; exact (onePoint_iff h4).mp ha
      · split at h6 <;> cases h6
    have : m = n := by omega
    subst this
    rw [hw, num?_inj hm h2]

/-- With two private numbers, a constraint with one of them in place is always in the class. -/
theorem fix_two {c : Con} {i a : Nat} (hl : c.cs.length = 2) (hi : i < 2) :
    oneNeg (c.fix i a).cs = true := by
  obtain ⟨g, cs, k⟩ := c
  match cs, hl with
  | [x, y], _ =>
    match i, hi with
    | 0, _ =>
      simp only [Con.fix, cAt, addAt, oneNeg, nonneg, List.all_nil, Int.add_left_neg]
      rw [ite_eq_right (Int.lt_irrefl 0)]
      split <;> rfl
    | 1, _ =>
      simp only [Con.fix, cAt, addAt, oneNeg, nonneg, List.all_cons, List.all_nil, Int.add_left_neg]
      split <;> rfl

/-! ## The source of witnesses -/

/-- The witness at proposed numbers, checked on `e`, which is the body or the line of an alternative. -/
def tryPoint {Γ : Ctx} {c : Ty} {body e : Tm Γ c} (input : Inp Γ)
    (back : ∀ {us : List Nat} {v : Val c}, Reaches us (Inp.env input) e v → Derives (Inp.env input) body v)
    (law : List Nat → Cleap.Bridge.NegTable.SelectionLaw) : Option (List Nat) → Option (GenWitness body input)
  | none => none
  | some us => match h : valueBin us (Inp.env input) e with
    | some v => some ⟨⟨v, (valueBin_sound h).1, back (valueBin_sound h).2⟩, law us⟩
    | none => none

/-- **A witness from the guards**: at their least numbers; where step M7's search gives none, at the least
numbers of the guards that are differences (step M8.2), then at raised points (step M8.3). Each is a proposal,
and every guard is checked at it. `trim` keeps the unknowns that the body binds before a choice. -/
def guardWitness? {Γ : Ctx} {c : Ty} {body : Tm Γ c} (e : Tm Γ c) (input : Inp Γ)
    (back : ∀ {us : List Nat} {v : Val c}, Reaches us (Inp.env input) e v → Derives (Inp.env input) body v)
    (trim : List Nat → List Nat) : Option (GenWitness body input) :=
  match tryPoint input back (fun us => .leastNumbers (trim us)) (leastOf (Inp.env input) e) with
  | some w => some w
  | none =>
    match tryPoint input back (fun us => .leastNumbers (trim us)) (some (Cleap.Bridge.Diff.diffPoint (Inp.env input) e)) with
    | some w => some w
    | none => tryPoint input back (fun us => .sharedNumbers (trim us)) (sharedPoint? (Inp.env input) e)

/-- The witness from the guards of a body without choices. -/
def least {Γ : Ctx} {c : Ty} (body : Tm Γ c) : WitnessSource body := fun input =>
  guardWitness? body input (fun h => h.derives) id

/-- **The source of the generated `q.witness?`**: the selection law where it applies (steps R4, M5), else
the least numbers that satisfy the guards. -/
def source {Γ : Ctx} {c : Ty} (body : Tm Γ c) : WitnessSource body := fun input =>
  if WitnessLaw.applies body then WitnessLaw.source body input else least body input

/-- Where the selection law applies, nothing changes: `none` exactly when there is no result. -/
theorem source_complete {Γ : Ctx} {a : Ty} {body : Tm Γ a} (ha : WitnessLaw.applies body = true)
    {input : Inp Γ} (hρ : EnvTotal (Inp.env input)) :
    source body input = none ↔ ¬ ∃ v, Total v ∧ Derives (Inp.env input) body v := by
  unfold source
  rw [ite_eq_left ha]
  exact WitnessLaw.source_complete ha hρ

/-! ## Why there is no answer (X5) -/

/-- **Why a request for any result has no answer**: the result is not a sum of numbers; the search was still
climbing; the guards clash, contradict one another round a cycle (step M8.2), or are refuted by cases (step M9.2),
and the table lacks the rule; a case was left open where a guard that pushes up two was shared out, with the first
reason and how many were left (steps M8.3, M9.1); or the numbers found fail at a guard that has an operand which is
no number at this input. Guards are numbered from 1. -/
inductive Why where
  | cycle (edges : List Cleap.Bridge.Diff.Edge)
  | tree (steps : List Step)
  | result
  | climbing
  | clash (guard : Nat) (reached : List Nat)
  | shared (first : Open) (left : Nat)
  | operand (guard : Nat)
  deriving DecidableEq, Repr

/-- Whether the reason is a refutation, which the table has no rule for. -/
def Why.refuted : Why → Bool
  | .cycle _ | .tree _ | .clash _ _ => true
  | _ => false

/-- The numbers of a case left open. -/
def openReached : Open → List Nat
  | .tooWide _ _ _ _ us | .pushesMore _ us | .climbing us => us
  | .spent => []

/-- A case left open, with its numbers from the outermost binder on, as every message has them. -/
def outward : Open → Open
  | .tooWide g l m w us => .tooWide g l m w us.reverse
  | .pushesMore g us => .pushesMore g us.reverse
  | .climbing us => .climbing us.reverse
  | .spent => .spent

/-- The first leading guard that fails at the numbers. -/
def firstFail? : List Nat → {Γ : Ctx} → {c : Ty} → Env Γ → Tm Γ c → Option Nat
  | [], _, _, ρ, e => firstNot? (atomTrue ρ) (leadAtoms e) 1
  | u :: us, _, _, ρ, .let_ (a := .nat) .free body => firstFail? us (.cons (.ofNat u) ρ) body
  | _ :: _, _, _, _, _ => none

/-- The reason, or none where the numbers found are a witness. -/
def why? {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) : Option Why :=
  match solveOf ρ e with
  | .clash g x => some (.clash g x.reverse)
  | .climbing => match Cleap.Bridge.Diff.cycle? ρ e with
    | some p => some (.cycle (Cleap.Bridge.Diff.walkEdges (Cleap.Bridge.Diff.guardEdges ρ e) p.2))
    | none => some .climbing
  | .least _ =>
    if sumBody e then match shareOf ρ e with
      | .found y => (firstFail? y.reverse ρ e).map .operand
      | .refuted ss => some (.tree ss)
      | .undecided w k => some (.shared (outward w) k)
    else some .result

open Cleap.Bridge.NegTable (OutcomeG AnyExplained AnyRequest NegQuery Table RuleLib TableChecker) in
/-- Why an absence request has no answer, from its request (what `#logic_neg_show` reads beside an
unanswered reply). -/
def outcomeWhy {Γ : Ctx} {a : Ty} {L : RuleLib} {ck : TableChecker L} {q : NegQuery Γ a}
    {tbl : Table L.Root} {req : AnyRequest q.body}
    (_ : OutcomeG q req.input (AnyExplained ck q tbl req)) : Option Why :=
  why? (Inp.env req.input) q.body

/-! ## A rule that is left out (step M9.4) -/

open Cleap.Bridge.AbsCases (RootX pairProposer findAtXS findAtX findAtXS_eq findAtX_sound) in
open Cleap.Bridge.ValRule (libXV) in
/-- **A rule outside the table that answers** (D9): it was run on this body at this input, and it gave a certificate.
Its own budget: at most eight constraints on at most four private numbers. -/
def leftOut? {Γ : Ctx} {c : Ty} (names : List libXV.Root) (ρ : Env Γ) (e : Tm Γ c) : Option RootX :=
  let s := system (numIx ρ) 0 e
  if s.1 ≤ 4 ∧ s.2.length ≤ 8 then
    [RootX.parity, .freeN].find? fun r => !names.contains (.inl r) && (findAtXS true pairProposer [] r ρ e).isSome
  else none

open Cleap.Bridge.AbsCases (RootX pairProposer findAtXS findAtXS_eq findAtX_sound checkX) in
open Cleap.Bridge.ValRule (libXV) in
/-- **What is named is not in the table, and has a certificate that no value is a result.** -/
theorem leftOut?_spec {Γ : Ctx} {c : Ty} {names : List libXV.Root} {ρ : Env Γ} {e : Tm Γ c} {r : RootX}
    (h : leftOut? names ρ e = some r) :
    names.contains (Sum.inl r : libXV.Root) = false ∧ ∃ k, k.root = r ∧ checkX k ρ e = true := by
  unfold leftOut? at h
  dsimp only at h
  split at h
  · have h := List.find?_some h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h2
    rw [findAtXS_eq] at hk
    exact ⟨by simpa only [Bool.not_eq_true'] using h1, k, findAtX_sound hk⟩
  · cases h

section LeftOut
open Cleap.Bridge.NegTable (OutcomeG Explained AnyExplained Request AnyRequest NegQuery Table TableChecker)
open Cleap.Bridge.ValRule (libXV)
variable {Γ : Ctx} {a : Ty} {ck : TableChecker libXV} {q : NegQuery Γ a} {tbl : Table libXV.Root}

/-- The rule left out that answers, for a request for any result to the command's library (what `#logic_neg_show`
reads beside an unanswered reply). -/
def outcomeAnyLeftOut {req : AnyRequest q.body} (_ : OutcomeG q req.input (AnyExplained ck q tbl req)) :
    Option Cleap.Bridge.AbsCases.RootX :=
  leftOut? tbl.names (Inp.env req.input) q.body

/-- The same for a requested value: no result at all, so not this one. -/
def outcomeLeftOut {req : Request q.body} (_ : OutcomeG q req.input (Explained ck q tbl req)) :
    Option Cleap.Bridge.AbsCases.RootX :=
  leftOut? tbl.names (Inp.env req.input) q.body

end LeftOut

/-- The text for a rule left out. -/
def leftOutText (label : String) : String :=
  s!"the rule {label}, which is not in the table, finds no result at this input"

/-- The text of a case left open. -/
def openText (names : List String) : Open → String
  | .tooWide g d m w us =>
    s!"guard {g} lacks {d} at {NegTable.numbersText names us}; to share that between two private unknowns, the one tried first is raised by 0 to {m}, which is {w} ways, and at most {wide} are tried"
  | .pushesMore g us => s!"guard {g} pushes up three or more private unknowns, and fails at {NegTable.numbersText names us}"
  | .climbing us => s!"still climbing after {fuel} steps, from {NegTable.numbersText names us}"
  | .spent => s!"the first {points} ways to raise the private unknowns gave no answer"

/-- The text of a missing answer, with the private unknowns' names, outermost first. -/
def Why.render (names : List String) : Why → String
  | .result => "undecided: no witness is looked for, since the result is not read as a sum of numbers"
  | .climbing => s!"undecided: still climbing after {fuel} steps towards numbers that satisfy the guards"
  | .operand g => s!"undecided: guard {g} has an operand that is not a number at this input"
  | .clash g us => s!"no result: guard {g} fails at {NegTable.numbersText names us} and above, and the other guards allow nothing smaller; the rule guardsClash, which certifies this, is not in the table"
  | .cycle es => s!"no result: the guards contradict one another: {Cleap.Bridge.Diff.cycleText names.reverse es}; the rule guardsClash, which certifies this, is not in the table"
  | .tree ss => s!"no result: each way to share out what a guard lacks is refuted ({Cleap.Bridge.ValRule.treeText ss}); the rule guardsClash, which certifies this, is not in the table"
  | .shared w k => s!"undecided: {openText names w} ({k} {if k = 1 then "case" else "cases"} left open)"

/-- One node of a tree in words, indented by its depth; `names` are those of the private unknowns, outermost first. -/
def rowText (names : List String) : Row → String
  | .clash d g us => s!"{pad d}{who g} fails at {NegTable.numbersText names us} and above"
  | .cycle d es us => s!"{pad d}from {NegTable.numbersText names us} on, the guards contradict one another: {Cleap.Bridge.Diff.cycleText names.reverse es}"
  | .split d g l w us => s!"{pad d}{who g} lacks {l} at {NegTable.numbersText names us}, shared between two private unknowns in {w} ways, each refuted:"
where
  pad (d : Nat) : String := "".pushn ' ' (2 * d + 2)
  who : Nat → String
    | 0 => "the value"
    | g => s!"guard {g}"

end Cleap.Bridge.AnyWitness
