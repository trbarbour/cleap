import Cleap.Tests.ExactStore
import KicsLean.BranchSearch

/-!
# Tests of the branch search (step C3a)

doc/TASK-C3a.md B1–B11, over hand-built `KicsLean.N.L` terms. `combSolver` (from the exact-store tests)
proposes a small model or a closure with multipliers in `{-1, 0, 1}`; credit `0` gives it no
allowance, so every non-empty log is unresolved.

* **B1/V2**: guards `x = 0` then `x = 1`, credit 0: one unresolved candidate, `undecided`; its branch
  is valid and no valuation holds for it.
* **B2**: the same with credit 5: closed; exhaustive and empty.
* **B3**: the same key twice, same payload: logged once. Another payload: refused.
* **B4**: `x =:= succ y`, then `x = 0`: closed on the exact store.
* **B5**: `x =:= y`, then `x = 0`, `y = 1`: closed.
* **B6**: the tagged siblings: exactly the two tagged (x, value) pairs are solutions.
* **B7**: a guarded `failed`, credit 0: exhaustive and empty.
* **B8**: a guard in an unselected alternative, or in an argument a function drops, asserts nothing.
* **B9**: `x + x = 2`: one column, coefficient 2; witnessed with `x = 1`.
* **B10**: a pair-typed ID, or a field of a root decided to zero: refused.
* **B11**: K12: the binding-only search on B1's term reports no answer and is not exhaustive (an
  atom guard probes as a cut); B7's term is not exhaustive there either; B8's still is; a generated
  type's probe cuts on an atom guard (doc/reports/REPORT-C3a.md §5).
-/

namespace Cleap.Tests.Branch

open KicsLean
open Cleap.Tests.ExactStore (natCtx pairCtx combSolver)
open Cleap.Tests.Constrained (xId yId)

def g0 : ID := .prog [9]
def g1 : ID := .prog [10]
def g2 : ID := .prog [11]
/-- The choice ID of the tagged siblings: a branch site. -/
def c6 : ID := .prog [20]

/-- `x = c`. -/
def eqC (x : ID) (c : Int) : LinAtom := ⟨[(x, 1)], -c, .eq⟩

/-- Path `[20]` is a branch site; every other root is a number. -/
def ctx6 : TypingCtx := fun p => if p = [20] then some .branch else some (.data .nat)

/-- What a result shows: per candidate the log length, whether unresolved, and the model;
then `undecided`, exhaustive, refused keys. -/
def view (r : BSearchResult KicsLean.N.L) : List (Nat × Bool × List Int) × Bool × Bool × List Refusal :=
  (r.candidates.map fun c => (c.answer.branch.log.length, c.label.isUnresolved,
      match c.label with | .witnessed m => m | .unresolved => []),
    r.flags.undecided, r.exhaustive, r.refused)

theorem eqC_truth {σ : Valuation} {x : ID} {c : Int} (h : (eqC x c).truth σ = true) :
    ∃ n, KicsLean.N.L.decode (σ x) = some n ∧ (n : Int) = c := by
  simp only [LinAtom.truth, LinAtom.truthR, eqC, LinAtom.sumRead] at h
  cases hd : KicsLean.N.L.decode (σ x) with
  | none => simp [hd] at h
  | some n =>
    simp only [hd, LinAtom.relHolds, decide_eq_true_eq] at h
    exact ⟨n, rfl, by omega⟩

/-! ## B1, V2, B2 -/

def b1 : KicsLean.N.L := .guard g1 (.atom (eqC xId 0)) (.guard g2 (.atom (eqC xId 1)) (.hole xId))

theorem b1_view : view (searchB natCtx combSolver 0 b1 10) = ([(2, true, [])], true, false, []) := by
  decide +kernel

/-- The branch of B1's candidate. -/
def b1Branch : Branch := ⟨[], [(g2, eqC xId 1), (g1, eqC xId 0)]⟩

theorem b1_branch :
    (searchB natCtx combSolver 0 b1 10).candidates.map (fun c => (c.answer.branch.map,
      c.answer.branch.log)) = [(b1Branch.map, b1Branch.log)] := by
  decide +kernel

/-- **V2.** The branch is valid … -/
theorem b1_valid : b1Branch.Valid natCtx :=
  Branch.Valid.post (Branch.Valid.post (Branch.valid_root natCtx) (by decide) (by decide +kernel))
    (by decide) (by decide +kernel)

/-- … and no valuation holds for it. -/
theorem b1_unsat (σ : Valuation) : ¬ b1Branch.Holds natCtx σ := by
  intro h
  obtain ⟨n, hn, h1⟩ := eqC_truth (h.atoms _ (List.mem_cons_self ..))
  obtain ⟨n', hn', h0⟩ := eqC_truth (h.atoms _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  rw [hn] at hn'; cases hn'; omega

theorem b2_view : view (searchB natCtx combSolver 5 b1 10) = ([], false, true, []) := by
  decide +kernel

/-! ## B3 -/

def b3same : KicsLean.N.L := .guard g1 (.atom (eqC xId 0)) (.guard g1 (.atom (eqC xId 0)) (.hole xId))
def b3other : KicsLean.N.L := .guard g1 (.atom (eqC xId 0)) (.guard g1 (.atom (eqC xId 1)) (.hole xId))

theorem b3_same : view (searchB natCtx combSolver 5 b3same 10) = ([(1, false, [0])], false, true, []) := by
  decide +kernel

/-- The invalid-translation outcome: the key is refused and the round is not exhaustive. -/
theorem b3_other : view (searchB natCtx combSolver 5 b3other 10) =
    ([], false, false, [⟨g1, .clash⟩]) := by
  decide +kernel

/-! ## B4, B5 -/

def b4 : KicsLean.N.L := .guard g0 (.bind [(xId, .ctor 1 1), (.arg 0 xId, .alias yId)])
  (.guard g1 (.atom (eqC xId 0)) (.hole xId))

theorem b4_closed : view (searchB natCtx combSolver 5 b4 10) = ([], false, true, []) := by
  decide +kernel

def b5 : KicsLean.N.L := .guard g0 (.bind [(xId, .alias yId)])
  (.guard g1 (.atom (eqC xId 0)) (.guard g2 (.atom (eqC yId 1)) (.hole xId)))

theorem b5_closed : view (searchB natCtx combSolver 5 b5 10) = ([], false, true, []) := by
  decide +kernel

/-! ## B6: the tagged siblings -/

def b6alts : Nat → KicsLean.N.L := fun k =>
  if k = 0 then .guard g1 (.atom (eqC xId 0)) .zero else .guard g2 (.atom (eqC xId 1)) (.succ .zero)

def b6 : KicsLean.N.L := .choice c6 [0, 0] b6alts

/-- What B6's round reports, per candidate: the value as a number, the log, and the model. -/
theorem b6_view :
    (searchB ctx6 combSolver 5 b6 10).candidates.map (fun c => (c.answer.value.toNat?,
      c.answer.branch.log, c.label)) =
      [(some 0, [(g1, eqC xId 0)], .witnessed [0]), (some 1, [(g2, eqC xId 1)], .witnessed [1])] := by
  decide +kernel

theorem b6_exhaustive : (searchB ctx6 combSolver 5 b6 10).exhaustive = true := by
  decide +kernel

theorem b6_good : Completes.Good (β := Nat) b6 := by
  refine KicsLean.N.L.Good.choice (Γ := []) trivial fun k a hk => ?_
  match k, hk with
  | 0, _ => exact .guard ⟨trivial, fun _ h => nomatch h⟩ .zero
  | 1, _ => exact .guard ⟨trivial, fun _ h => nomatch h⟩ (.succ .zero)

theorem b6_typed : TermTyping.Typed (β := Nat) ctx6 b6 := by
  refine KicsLean.N.L.Typed.choice (fun k a hk => ?_) fun k => ?_
  · match k, hk with
    | 0, h => cases h; exact ⟨rfl, rfl⟩
    | 1, h => cases h; exact ⟨rfl, rfl⟩
  · by_cases hk : k = 0
    · simp only [b6alts, hk, if_true]; exact .guard trivial .zero
    · simp only [b6alts, hk, if_false]; exact .guard trivial (.succ .zero)

/-- A value that reads as the number `n` has the instance `n` only. -/
theorem instance_toNat {σ : Valuation} :
    ∀ {x : KicsLean.N.L} {n v : Nat}, x.toNat? = some n → Instance σ x v → v = n
  | .zero, n, v, h, hI => by
    simp only [KicsLean.N.L.toNat?, Option.some.injEq] at h
    simp only [Instance, Semantics.sem, KicsLean.N.L.sem, Sem.value.injEq] at hI; omega
  | .succ x, n, v, h, hI => by
    simp only [KicsLean.N.L.toNat?] at h
    cases hx : x.toNat? with
    | none => simp [hx] at h
    | some m =>
      simp only [hx, Option.map_some, Option.some.injEq] at h
      simp only [Instance, Semantics.sem, KicsLean.N.L.sem] at hI
      cases hs : KicsLean.N.L.sem σ x with
      | value w =>
        rw [hs] at hI; simp only [Sem.map, Sem.value.injEq] at hI
        have := instance_toNat (σ := σ) hx hs; omega
      | fail => rw [hs] at hI; cases hI
      | cut => rw [hs] at hI; cases hI
  | .choice .., _, _, h, _ | .fail, _, _, h, _ | .hole _, _, _, h, _ | .guard .., _, _, h, _
  | .cut, _, _, h, _ => by simp [KicsLean.N.L.toNat?] at h

/-- The two candidates of B6. -/
theorem b6_two : ∃ c0 c1, (searchB ctx6 combSolver 5 b6 10).candidates = [c0, c1] ∧
    c0.answer.value.toNat? = some 0 ∧ c0.answer.branch.log = [(g1, eqC xId 0)] ∧
    c0.label = .witnessed [0] ∧
    c1.answer.value.toNat? = some 1 ∧ c1.answer.branch.log = [(g2, eqC xId 1)] ∧
    c1.label = .witnessed [1] := by
  have h := b6_view
  revert h
  generalize (searchB ctx6 combSolver 5 b6 10).candidates = cs
  intro h
  match cs, h with
  | [c0, c1], h =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at h
    exact ⟨c0, c1, rfl, h.1.1, h.1.2.1, h.1.2.2, h.2.1, h.2.2.1, h.2.2.2⟩
  | [], h | [_], h | _ :: _ :: _ :: _, h => simp at h

/-- Every solution a candidate reports is one of the two tagged pairs. -/
theorem b6_only {σ : Valuation} {v : Nat} {c : Candidate KicsLean.N.L}
    (hc : c ∈ (searchB ctx6 combSolver 5 b6 10).candidates) (hH : c.answer.branch.Holds ctx6 σ)
    (hI : Instance σ c.answer.value v) :
    (KicsLean.N.L.decode (σ xId) = some 0 ∧ v = 0) ∨ (KicsLean.N.L.decode (σ xId) = some 1 ∧ v = 1) := by
  obtain ⟨c0, c1, hcs, hv0, hl0, -, hv1, hl1, -⟩ := b6_two
  rw [hcs] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · have ha := hH.atoms
    rw [hl0] at ha
    obtain ⟨n, hn, h0⟩ := eqC_truth (ha _ (List.mem_cons_self ..))
    have : n = 0 := by omega
    subst this
    exact .inl ⟨hn, instance_toNat hv0 hI⟩
  · have ha := hH.atoms
    rw [hl1] at ha
    obtain ⟨n, hn, h1⟩ := eqC_truth (ha _ (List.mem_cons_self ..))
    have : n = 1 := by omega
    subst this
    exact .inr ⟨hn, instance_toNat hv1 hI⟩

/-- **B6.** Exactly the two tagged assignments are solutions: each is held by a reported
candidate (S3), and every reported solution is one of them (so the crossed pairs `x = 0, 1` and
`x = 1, 0` are rejected). With `b6_exhaustive` and S2, nothing else is a solution of the program. -/
theorem b6_exact :
    (∃ σ, ∃ c ∈ (searchB ctx6 combSolver 5 b6 10).candidates, c.answer.branch.Holds ctx6 σ ∧
        Instance σ c.answer.value 0 ∧ KicsLean.N.L.decode (σ xId) = some 0) ∧
    (∃ σ, ∃ c ∈ (searchB ctx6 combSolver 5 b6 10).candidates, c.answer.branch.Holds ctx6 σ ∧
        Instance σ c.answer.value 1 ∧ KicsLean.N.L.decode (σ xId) = some 1) ∧
    (∀ σ (v : Nat), ∀ c ∈ (searchB ctx6 combSolver 5 b6 10).candidates,
        c.answer.branch.Holds ctx6 σ → Instance σ c.answer.value v →
        (KicsLean.N.L.decode (σ xId) = some 0 ∧ v = 0) ∨
          (KicsLean.N.L.decode (σ xId) = some 1 ∧ v = 1)) := by
  obtain ⟨c0, c1, hcs, hv0, -, hw0, hv1, -, hw1⟩ := b6_two
  have mem0 : c0 ∈ (searchB ctx6 combSolver 5 b6 10).candidates := by
    rw [hcs]; exact List.mem_cons_self ..
  have mem1 : c1 ∈ (searchB ctx6 combSolver 5 b6 10).candidates := by
    rw [hcs]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  refine ⟨?_, ?_, fun σ v c hc hH hI => b6_only hc hH hI⟩
  · obtain ⟨σ, v, hH, hI⟩ :=
      searchB_witnessed (S := ctx6) combSolver 5 10 b6_good b6_typed mem0 hw0
    have hv := instance_toNat hv0 hI
    subst hv
    rcases b6_only mem0 hH hI with ⟨hx, -⟩ | ⟨-, h⟩
    · exact ⟨σ, c0, mem0, hH, hI, hx⟩
    · cases h
  · obtain ⟨σ, v, hH, hI⟩ :=
      searchB_witnessed (S := ctx6) combSolver 5 10 b6_good b6_typed mem1 hw1
    have hv := instance_toNat hv1 hI
    subst hv
    rcases b6_only mem1 hH hI with ⟨-, h⟩ | ⟨hx, -⟩
    · cases h
    · exact ⟨σ, c1, mem1, hH, hI, hx⟩

/-! ## B7, B8 -/

def b7 : KicsLean.N.L := .guard g1 (.atom (eqC xId 0)) .fail

theorem b7_empty : view (searchB natCtx combSolver 0 b7 10) = ([], false, true, []) := by
  decide +kernel

/-- An atom guard in the alternative a binding guard deselects. -/
def b8alt : KicsLean.N.L := .guard g0 (.bind [(c6, .ctor 0 0)])
  (.choice c6 [0, 0] fun k => if k = 0 then .zero else .guard g1 (.atom (eqC xId 0)) .zero)

theorem b8_alt : view (searchB ctx6 combSolver 0 b8alt 10) = ([(0, false, [])], false, true, []) := by
  decide +kernel

/-- A function that never inspects its argument. -/
def dropArg (_ : KicsLean.N.L) : KicsLean.N.L := .zero

theorem b8_arg :
    view (searchB natCtx combSolver 0 (dropArg (.guard g1 (.atom (eqC xId 0)) .zero)) 10) =
      ([(0, false, [])], false, true, []) := by
  decide +kernel

/-! ## B9 -/

def twoX : LinAtom := ⟨[(xId, 1), (xId, 1)], -2, .eq⟩

theorem b9_columns : AtomLog.cols [(g1, twoX)] = [xId] ∧
    AtomLog.toAtoms [(g1, twoX)] = [.eq ⟨[2], -2⟩] := by
  decide +kernel

theorem b9_view :
    view (searchB natCtx combSolver 5 (.guard g1 (.atom twoX) (.hole xId)) 10) =
      ([(1, false, [1])], false, true, []) := by
  decide +kernel

/-! ## B10 -/

/-- `x` is a pair in `pairCtx`. -/
theorem b10_pair :
    view (searchB pairCtx combSolver 5 (.guard g1 (.atom (eqC xId 0)) (.hole yId)) 10) =
      ([], false, false, [⟨g1, .wrongType⟩]) := by
  decide +kernel

/-- `x` is decided to zero, so its field is not live. -/
theorem b10_dead :
    view (searchB natCtx combSolver 5 (.guard g0 (.bind [(xId, .ctor 0 0)])
      (.guard g1 (.atom (eqC (.arg 0 xId) 0)) (.hole xId))) 10) =
      ([], false, false, [⟨g1, .deadField⟩]) := by
  decide +kernel

/-- `x` is a Boolean in `boolXCtx`. -/
def boolXCtx : TypingCtx := fun _ => some (.data .bool)

/-- **F1 of doc/TASK-B1.md, wrong type**: an atom over a Boolean-typed ID is refused as a wrong
type (B1.5, R9); `b3_other` is the clash and `b10_dead` the dead field. -/
theorem f1_bool :
    view (searchB boolXCtx combSolver 5 (.guard g1 (.atom (eqC xId 0)) (.hole xId)) 10) =
      ([], false, false, [⟨g1, .wrongType⟩]) := by
  decide +kernel

/-- `[20]` a branch site, `y` a Boolean, every other root a number. -/
def ctxMix : TypingCtx := fun p =>
  if p = [20] then some .branch else if p = [1] then some (.data .bool) else some (.data .nat)

/-- **One key on two branches** (Astra, `doc/REVIEW-97-104.md` §2): `g1` is refused on each
branch with that branch's reason, a dead field (`x` undecided, so `x`'s field is not live) and a
wrong type (`y` a Boolean). The entries are per refusal, never merged by key. -/
theorem refused_twice :
    view (searchB ctxMix combSolver 5 (.choice c6 [0, 0] fun k =>
      if k = 0 then .guard g1 (.atom (eqC (.arg 0 xId) 0)) (.hole xId)
      else .guard g1 (.atom (eqC yId 0)) (.hole xId)) 10) =
      ([], false, false, [⟨g1, .wrongType⟩, ⟨g1, .deadField⟩]) := by
  decide +kernel

/-- **One atom, two bad references**: a dead field and a Boolean. The reason is the dead field,
by the fixed priority of `refusalOf` (out of scope first; `refusalOf_wrongType_iff` asks every
reference in scope). -/
theorem refused_both :
    view (searchB ctxMix combSolver 5
      (.guard g1 (.atom ⟨[(.arg 0 xId, 1), (yId, 1)], 0, .eq⟩) (.hole xId)) 10) =
      ([], false, false, [⟨g1, .deadField⟩]) := by
  decide +kernel

/-! ## B11: K12 -/

/-- The binding-only round of `t`. -/
def bonly (t : KicsLean.N.L) : Result KicsLean.N.L := bfs t 10 [[]] [] ⟨[], Flags.none, 0⟩

/-- **B11 (K12).** The binding-only search on B1's term reports no answer and does not call the
result exhaustive: the atom guard probes as a cut (`Check.atom`), which sets `narrowingCut`. -/
theorem b11 : (bonly b1).answers.length = 0 ∧ (bonly b1).flags.narrowingCut = true ∧
    (bonly b1).flags.exhaustive = false := by
  decide +kernel

/-- B7's term (a guarded `failed`) is not exhaustive under the binding-only search either: the
guard cuts before the failure is reached. This is the price of K12; the branch search decides it
(`b7_empty`). -/
theorem b11_b7 : (bonly b7).flags.exhaustive = false := by
  decide +kernel

/-- An atom guard in a deselected alternative is never probed: still exhaustive, with its value. -/
theorem b11_b8 : (bonly b8alt).answers.map (·.value.toNat?) = [some 0] ∧
    (bonly b8alt).flags.exhaustive = true := by
  decide +kernel

/-- On a generated type, an atom guard probes as a cut. -/
theorem b11_generated :
    (match Normalize.probe [] (NonDet.guard g1 (.atom (eqC xId 0)) NonDet.fail : Cleap.Tests.N.L)
      with | .cut => true | _ => false) = true := by
  decide +kernel

/-- The branch search on the same term is not exhaustive (B1). -/
theorem b11_branch : (searchB natCtx combSolver 0 b1 10).exhaustive = false := by
  decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Tests.Branch.b6_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms b6_exact
/-- info: 'Cleap.Tests.Branch.b1_unsat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms b1_unsat

end Cleap.Tests.Branch
