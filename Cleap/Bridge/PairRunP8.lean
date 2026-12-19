import Cleap.Bridge.Statement
import Cleap.Bridge.FaithfulProd
import Cleap.Bridge.Encoding
import Cleap.Bridge.PathRun
import Cleap.Bridge.PairRoute
import Cleap.Std.Peano
import Cleap.Std.Prod
import KicsLean.PairField

/-!
# Cleap.Bridge.PairRunP8: a constrained pair through the running search (step P8.1, P8.3, P8.4)

doc/TASK-P8.md G1, G3, G4, G5, I1–I4; M5, M7. The fields are the generated numbers
`Cleap.Tests.N.L` (their `BranchTerm` by transport, G1), the pair is the owner's
(`Cleap.Std.ProdBranch`, G2). Nothing here is special to pairs between the instances and
`Certified`: every claim is an application of the general theorems at the product type.

* **I1.** A top-level pair of two root holes is good at the empty scope, and stays good under
  erasure by the **closed** law (`BranchTerm.erase_good_nil`): it never reaches a non-empty scope,
  so it does not test M1.
* **I2** (pinned as the goal, below): with the closed laws only, the case `mk` of the induction
  that erasure keeps a pair good fails below a choice.
* **G3, the scope test.** `scopeT` narrows the number root `x`; its successor alternative builds a
  pair whose left field is the hole of `x`'s child (good only at the scope the choice extends) and
  whose right field is below a guard that posts `y ≥ 1`.
* **G4, G5, I3, I4.** `constrainedPair`: under `x ≥ 1`, the pair of the hole `x` twice. Certified
  from goodness and typing; the round's witness has one column, `x`, at 1; at every witnessed entry
  of every stream, one valuation holds, meets the certificate and gives the probe's own value the
  instance `(k, k)` with `k ≥ 1`; a solver model giving `x` three decodes both fields to three.
-/

namespace Cleap.Bridge.PairRunP8

open KicsLean Cleap.Bridge Cleap.Std.ProdInst

/-- A pair of generated numbers. -/
abbrev NP := Prod.L Cleap.Tests.N.L Cleap.Tests.N.L

def xI : ID := .prog [0]
def yI : ID := .prog [1]
def gA : ID := .prog [10]
def gB : ID := .prog [11]

/-- `z ≥ 1`, as `-z + 1 ≤ 0`. -/
def ge1 (z : ID) : LinAtom := ⟨[(z, -1)], 1, .le⟩
/-- `z ≤ 0`. -/
def le0 (z : ID) : LinAtom := ⟨[(z, 1)], 0, .le⟩

/-- `x` and `y` are numbers; nothing else has a type code. -/
def ctxP : TypingCtx := fun p => if p = [0] ∨ p = [1] then some (.data .nat) else none

theorem tc_x : typeCodeOf ctxP xI = some .nat := rfl
theorem tc_y : typeCodeOf ctxP yI = some .nat := rfl

/-! ## The truth of the atoms -/

theorem ge1_truth {σ : Valuation} {z : ID} (h : (ge1 z).truth σ = true) :
    ∃ k, KicsLean.N.L.decode (σ z) = some k ∧ 1 ≤ k := by
  simp only [LinAtom.truth, LinAtom.truthR, ge1, LinAtom.sumRead] at h
  cases hd : KicsLean.N.L.decode (σ z) with
  | none => rw [hd] at h; simp at h
  | some k =>
    rw [hd] at h
    simp only [LinAtom.relHolds, decide_eq_true_eq] at h
    exact ⟨k, rfl, by omega⟩

theorem ge1_truth_of {σ : Valuation} {z : ID} {k : Nat} (hd : KicsLean.N.L.decode (σ z) = some k)
    (hk : 1 ≤ k) : (ge1 z).truth σ = true := by
  simp only [LinAtom.truth, LinAtom.truthR, ge1, LinAtom.sumRead, hd, LinAtom.relHolds, decide_eq_true_eq]
  omega

theorem le0_truth {σ : Valuation} {z : ID} (h : (le0 z).truth σ = true) :
    KicsLean.N.L.decode (σ z) = some 0 := by
  simp only [LinAtom.truth, LinAtom.truthR, le0, LinAtom.sumRead] at h
  cases hd : KicsLean.N.L.decode (σ z) with
  | none => rw [hd] at h; simp at h
  | some k =>
    rw [hd] at h
    simp only [LinAtom.relHolds, decide_eq_true_eq] at h
    have : k = 0 := by omega
    rw [this]

/-! ## The joint meaning of a field hole -/

/-- A field hole means the decoding of its term, under the joint meaning too. -/
theorem semA_hole (σ : Valuation) (i : ID) :
    BranchTerm.semA σ (NonDet.hole i : Cleap.Tests.N.L) =
      .ofOption ((KicsLean.N.L.decode (σ i)).map Cleap.Tests.N.L.ofVal) := by
  rw [BranchTerm.noAtom_semA σ (BranchTerm.noAtom_hole i), Simulates.sem_hole]; rfl

/-- The pair of a hole twice: the diagonal of its decoding. -/
theorem semA_diag (σ : Valuation) (i : ID) (v : Cleap.Tests.N × Cleap.Tests.N) :
    Sem.seq2 Prod.mk (BranchTerm.semA σ (NonDet.hole i : Cleap.Tests.N.L))
        (BranchTerm.semA σ (NonDet.hole i : Cleap.Tests.N.L)) = .value v ↔
      ∃ k, KicsLean.N.L.decode (σ i) = some k ∧
        v = (Cleap.Tests.N.L.ofVal k, Cleap.Tests.N.L.ofVal k) := by
  rw [semA_hole]
  cases KicsLean.N.L.decode (σ i) with
  | none => simp [Sem.seq2, Sem.ofOption]
  | some k =>
    simp only [Option.map_some, Sem.ofOption, Sem.seq2, Sem.map, Sem.value.injEq,
      Option.some.injEq, exists_eq_left']
    exact eq_comm

/-! ## I1: a top-level pair of two root holes -/

def topPair : NP := .mk (.hole xI) (.hole yI)

theorem topPair_good : Simulates.Good [] topPair :=
  Good.mk (Simulates.hole_good trivial) (Simulates.hole_good trivial)

/-- **I1.** The closed law suffices: the fields are good at the empty scope. -/
theorem i1_erase : Simulates.Good [] (BranchTerm.erase topPair) :=
  BranchTerm.erase_good_nil topPair_good

/-! ## I2: the closed laws do not suffice below a choice

With the laws of `BranchTerm` as they were before step P8 (`erase_good` at `Γ = []` only), the
induction of `Cleap.Std.ProdBranch.erase_good` on the owner's goodness reaches, for `scopeT` below,
the case `mk` at the scope the choice extends, with the goal
```
ha : Simulates.Good [(.prog [0], 1)] (NonDet.hole (.arg 0 (.prog [0])) : Cleap.Tests.N.L)
⊢ Simulates.Good [(.prog [0], 1)] (BranchTerm.erase (NonDet.hole (.arg 0 (.prog [0]))))
```
while the closed law offers only `Simulates.Good [] t → Simulates.Good [] (erase t)`, and the
field `arg 0 x` is not in scope at `[]` (`i2_not_closed`): the premise can't be met. -/

/-- **I2.** The child field is not good at the empty scope, so the closed law can't be applied to
it. -/
theorem i2_not_closed : ¬ Simulates.Good [] (NonDet.hole (.arg 0 xI) : Cleap.Tests.N.L) := by
  intro h
  have hs := Simulates.good_scoped h
  change KicsLean.N.L.Scoped [] (KicsLean.NonDet.hole (.arg 0 xI)) at hs
  cases hs with
  | hole hi => exact absurd hi.2 (by simp)

/-! ## G3: the scope test -/

/-- The alternatives of narrowing `x`: zero beside the guarded `y`, or the hole of `x`'s child
beside it. -/
def scopeAlts (k : Nat) : NP :=
  if k = 0 then .mk .zero (.guard gB (.atom (ge1 yI)) (.hole yI))
  else .mk (.hole (.arg 0 xI)) (.guard gB (.atom (ge1 yI)) (.hole yI))

/-- **G3.** A choice whose alternative builds a pair, one field a hole of the child the choice
binds, the other below a guard that posts an atom. -/
def scopeT : NP := .choice xI [0, 1] scopeAlts

def scopeP : Program NP := fun _ _ => scopeT

theorem guarded_y_good (Γ : Scope) :
    Simulates.Good Γ (NonDet.guard gB (.atom (ge1 yI)) (NonDet.hole yI) : Cleap.Tests.N.L) := by
  show KicsLean.N.L.Good Γ (KicsLean.NonDet.guard gB (.atom (ge1 yI)) (KicsLean.NonDet.hole yI))
  exact .guard ⟨trivial, fun _ h => nomatch h⟩ (.hole trivial)

theorem scope_good : Simulates.Good [] scopeT := by
  refine Good.choice trivial fun k a hk => ?_
  match k, hk with
  | 0, h =>
    cases h
    exact Good.mk (by show KicsLean.N.L.Good _ KicsLean.N.L.zero; exact .zero) (guarded_y_good _)
  | 1, h =>
    cases h
    refine Good.mk (Simulates.hole_good ⟨trivial, 1, List.mem_cons_self, by decide⟩)
      (guarded_y_good _)

theorem guarded_y_typed :
    TermTyping.Typed ctxP (NonDet.guard gB (.atom (ge1 yI)) (NonDet.hole yI) : Cleap.Tests.N.L) := by
  show KicsLean.N.L.Typed ctxP (KicsLean.NonDet.guard gB (.atom (ge1 yI)) (KicsLean.NonDet.hole yI))
  exact .guard trivial (.hole tc_y)

theorem scope_typed : Prod.L.TY ctxP scopeT := by
  refine .choice (fun k a hk => ?_) fun k => ?_
  · match k, hk with
    | 0, h => cases h; exact ⟨_, rfl, rfl⟩
    | 1, h => cases h; exact ⟨_, rfl, rfl⟩
  · unfold scopeAlts
    split
    · exact .mk (by show KicsLean.N.L.Typed ctxP KicsLean.N.L.zero; exact .zero) guarded_y_typed
    · exact .mk (TermTyping.hole_typed (by rw [typeCodeOf_arg, tc_x]; rfl)) guarded_y_typed

/-- **G3, erasure and realisation keep it good** (the instance's laws, through the field's laws at
the scope `[(x, 1)]`). -/
theorem scope_erase_good : Simulates.Good [] (BranchTerm.erase scopeT) :=
  BranchTerm.erase_good scope_good

theorem scope_realize_good (σ : Valuation) : Simulates.Good [] (BranchTerm.realize σ scopeT) :=
  BranchTerm.realize_good σ scope_good

/-- **G3, certified**, from goodness and typing. -/
theorem scope_certified : Certified ctxP scopeP :=
  Certified.of_good_typed (fun _ => scope_good) (fun _ => scope_typed)

/-- What a round shows: the map, the log and the label of each candidate. -/
def bview (cs : List (Candidate NP)) :=
  cs.map fun c => (c.answer.branch.map, c.answer.branch.log,
    match c.label with | .witnessed m => some m | .unresolved => none)

/-- **G3, the run**: at round 3 of the default schedule (round 2 has only the zero alternative), both alternatives of `x`, each with `y ≥ 1`
posted, each witnessed. -/
theorem scope_round :
    bview (roundI ctxP 0 defaultSchedule scopeP 3).candidates =
      [([(xI, .ctor 0 0)], [(gB, ge1 yI)], some [1]),
       ([(xI, .ctor 1 1)], [(gB, ge1 yI)], some [1])] := by
  decide +kernel

/-- **G3, its answers are as its meaning says**: under any valuation that holds for a witnessed
candidate's branch, the instance of its value is the joint meaning of the program. -/
theorem scope_answers {slice : Nat} {sch : ISchedule} {stop : Bool} {js : List Nat} {j n : Nat}
    {c : Candidate NP} {m : List Int}
    (h : (j, n, c) ∈ (searchIStages ctxP slice sch stop scopeP js IRounds.start).witnesses)
    (hl : c.label = .witnessed m) :
    ∃ (σ : Valuation) (v : Cleap.Tests.N × Cleap.Tests.N), c.answer.branch.Holds ctxP σ ∧
      Instance σ c.answer.value v ∧ BranchTerm.semA σ scopeT = .value v :=
  let ⟨σ, v, hH, hI, hs, _⟩ := scope_certified slice sch stop js j n c m h hl
  ⟨σ, v, hH, hI, hs⟩

/-! ## G4: `constrainedPair` -/

/-- The pair of the hole `x` twice. -/
def diagX : NP := .mk (.hole xI) (.hole xI)

/-- **G4.** Under a guard `x ≥ 1`, the pair of the hole `x` twice. -/
def cpT : NP := .guard gA (.atom (ge1 xI)) diagX

def constrainedPair : Program NP := fun _ _ => cpT

theorem cp_good : Simulates.Good [] cpT :=
  Good.guard ⟨trivial, fun _ h => nomatch h⟩
    (Good.mk (Simulates.hole_good trivial) (Simulates.hole_good trivial))

theorem diagX_typed : Prod.L.TY ctxP diagX :=
  .mk (TermTyping.hole_typed tc_x) (TermTyping.hole_typed tc_x)

theorem cp_typed : Prod.L.TY ctxP cpT := .guard trivial diagX_typed

/-- **G4.** Certified, from goodness and typing: `Certified.of_good_typed` at the product type. -/
theorem cp_certified : Certified ctxP constrainedPair :=
  Certified.of_good_typed (fun _ => cp_good) (fun _ => cp_typed)

/-- The joint meaning of the diagonal. -/
theorem diag_semA (σ : Valuation) (v : Cleap.Tests.N × Cleap.Tests.N) :
    BranchTerm.semA σ diagX = .value v ↔ ∃ k, KicsLean.N.L.decode (σ xI) = some k ∧
      v = (Cleap.Tests.N.L.ofVal k, Cleap.Tests.N.L.ofVal k) :=
  semA_diag σ xI v

/-- **The joint meaning of `constrainedPair`**: the pairs `(k, k)` with `x` decoding to `k ≥ 1`. -/
theorem cp_semA (σ : Valuation) (v : Cleap.Tests.N × Cleap.Tests.N) :
    BranchTerm.semA σ cpT = .value v ↔ ∃ k, KicsLean.N.L.decode (σ xI) = some k ∧ 1 ≤ k ∧
      v = (Cleap.Tests.N.L.ofVal k, Cleap.Tests.N.L.ofVal k) := by
  have hg : BranchTerm.semA σ cpT =
      if (ge1 xI).truth σ then BranchTerm.semA σ diagX else .fail :=
    BranchTerm.semA_guard σ gA (ge1 xI) diagX
  rw [hg]
  constructor
  · intro h
    split at h
    · rename_i ht
      obtain ⟨k, hk, rfl⟩ := (diag_semA σ v).mp h
      obtain ⟨k', hk', h1⟩ := ge1_truth ht
      rw [hk] at hk'; cases hk'
      exact ⟨k, hk, h1, rfl⟩
    · cases h
  · rintro ⟨k, hk, h1, rfl⟩
    rw [if_pos (ge1_truth_of hk h1)]
    exact (diag_semA σ _).mpr ⟨k, hk, rfl⟩

/-! ## G5: the stream -/

/-- **G5, some round has a witnessed candidate** (round 1 of the default schedule, fee slice 0):
the root branch posts `x ≥ 1` and the leaf is witnessed with `x = 1`. -/
theorem cp_round1 :
    bview (roundI ctxP 0 defaultSchedule constrainedPair 1).candidates =
      [([], [(gA, ge1 xI)], some [1])] := by
  decide +kernel

/-- The shape of a candidate's value: the pair of two holes, read by their IDs. -/
def holePair? (t : NP) : Option (ID × ID) :=
  match t with
  | .mk (.hole a) (.hole b) => some (a, b)
  | _ => none

/-- **I3.** The witness's raw vector: one column, `x`; its value 1 (at least one); the value the
probe returned is the pair of the hole `x` twice, so both fields read that column. -/
theorem i3_raw : (roundI ctxP 0 defaultSchedule constrainedPair 1).candidates.map
    (fun c => (c.answer.branch.log.cols, holePair? c.answer.value,
      match c.label with | .witnessed m => some m | .unresolved => none)) =
    [([xI], some (xI, xI), some [1])] := by
  decide +kernel

/-- **G5 (M5).** At every witnessed entry of every stream (every schedule, fee slice, stopping
mode and list of indices): **one** valuation satisfies the branch's decisions and raw log, meets
`ModelCert` at the raw columns for the returned model, and gives the probe's own value the joint
instance `(k, k)`, where `x` decodes to `k ≥ 1`. From `Certified` alone, with no pair theorem. -/
theorem cp_witnessed_model {slice : Nat} {sch : ISchedule} {stop : Bool} {js : List Nat}
    {j n : Nat} {c : Candidate NP} {m : List Int}
    (h : (j, n, c) ∈ (searchIStages ctxP slice sch stop constrainedPair js IRounds.start).witnesses)
    (hl : c.label = .witnessed m) :
    ∃ (σ : Valuation) (k : Nat), c.answer.branch.Holds ctxP σ ∧
      Instance σ c.answer.value (Cleap.Tests.N.L.ofVal k, Cleap.Tests.N.L.ofVal k) ∧
      ModelCert σ c.answer.branch.log.cols m ∧ KicsLean.N.L.decode (σ xI) = some k ∧ 1 ≤ k := by
  obtain ⟨σ, v, hH, hI, hs, hM, -⟩ := cp_certified slice sch stop js j n c m h hl
  obtain ⟨k, hk, h1, rfl⟩ := (cp_semA σ v).mp hs
  exact ⟨σ, k, hH, hI, hM, hk, h1⟩

/-! ## I4: a solver model that gives `x` three -/

/-- The leaf of the round: the empty map, `x ≥ 1` posted. -/
def cpLeaf : Branch := ⟨[], [(gA, ge1 xI)]⟩

theorem cpLeaf_valid : cpLeaf.Valid ctxP :=
  (Branch.valid_root ctxP).post (g := gA) (a := ge1 xI) rfl (by decide)

/-- A solver that proposes `x = 3`. -/
def solver3 : List Linear.Atom → Linear.Verdict := fun _ => .model [3]

theorem leaf3 : leafLabel ctxP solver3 4 cpLeaf = some (.witnessed [3]) := by
  decide +kernel

/-- At the leaf, the probe passes the logged guard and returns the pair of the hole `x` twice. -/
theorem cpLeaf_probe : (match BranchProbe.bprobe cpLeaf cpT with
    | .value t => holePair? t | _ => none) = some (xI, xI) := by
  decide +kernel

/-- **I4.** At the leaf with the model `x = 3` (`joint_of_leaf`, at the probe's own value): one
valuation holds for the leaf, meets the certificate for `[3]`, and both fields decode to three. -/
theorem i4_three : ∃ σ : Valuation, cpLeaf.Holds ctxP σ ∧ ModelCert σ cpLeaf.log.cols [3] ∧
    Instance σ diagX (Cleap.Tests.N.L.ofVal 3, Cleap.Tests.N.L.ofVal 3) := by
  obtain ⟨σ, v, hH, hM, hI⟩ := joint_of_leaf (β := Cleap.Tests.N × Cleap.Tests.N) cpLeaf_valid
    leaf3 rfl (a := diagX) (TermTyping.probe_value (Compatible.nil ctxP) diagX_typed rfl)
  have hx : KicsLean.N.L.decode (σ xI) = some 3 := by
    have hc : cpLeaf.log.cols = [xI] := by decide
    obtain ⟨hN, he⟩ := hM
    rw [hc] at hN he
    have h0 := he 0 (by decide)
    have hs := hN xI (by decide)
    simp only [Linear.envAt, Linear.envOf] at h0
    cases hd : KicsLean.N.L.decode (σ xI) with
    | none => rw [hd] at hs; cases hs
    | some k =>
      have : ([xI] : List ID)[0]? = some xI := rfl
      rw [this, Option.bind_some, hd] at h0
      simp at h0
      rw [show k = 3 by omega]
  have hv : v = (Cleap.Tests.N.L.ofVal 3, Cleap.Tests.N.L.ofVal 3) := by
    have hI' : BranchTerm.semA σ diagX = .value v := by
      rw [BranchTerm.noAtom_semA σ (Cleap.Std.ProdBranch.NoAtom.mk (BranchTerm.noAtom_hole _)
        (BranchTerm.noAtom_hole _))]
      exact hI
    obtain ⟨k, hk, rfl⟩ := (diag_semA σ v).mp hI'
    rw [hx] at hk; cases hk; rfl
  exact ⟨σ, hH, hM, hv ▸ hI⟩

end Cleap.Bridge.PairRunP8
