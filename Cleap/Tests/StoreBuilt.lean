import KicsLean.StoreBuilt
import Cleap.Tests.ExactStore

/-!
# Tests of the store theorem (step S4, A2: K1–K3)

* **K1**, the brute-force regression of the brief (`k1Cases`): over two number roots `x`, `y` and their
  fields `x.0`, `y.0`, every map whose entries are zero, successor or an alias between these four
  IDs (one entry per ID or none: 6⁴ = 1296 maps), filtered to those whose keys and alias targets are
  scoped and that are compatible, and every list of distinct scoped IDs among the four as columns:
  `exactOK` holds in every case. Acyclicity is not asked, so alias cycles are included.
  `exactStore_of_valid` proves it for every valid branch; this pins the evidence the brief had.
* **K2** (`k2_store`, `k2_unresolved`): the unsatisfiable valid branch `x = 0 ∧ x ≥ 1` has its store
  built, and the driver leaves it unresolved: not refused for want of a store.
* **K3** (`k3_none`, `k3_refused`): a logged column of pair type: not valid (the post is refused
  with `wrongType` by the search), and no store; outside E3's premise.
-/

namespace Cleap.Tests.StoreBuilt

open KicsLean
open KicsLean.Linear
open Cleap.Tests.Constrained (xId yId)

/-- Every root has the number type code. -/
def natCtx : TypingCtx := fun _ => some (.data .nat)

def ids : List ID := [xId, yId, .arg 0 xId, .arg 0 yId]

/-- The decisions an ID may have: none, zero, successor, or an alias to another of the four. -/
def choicesFor (u : ID) : List (Option Decision) :=
  [none, some (.ctor 0 0), some (.ctor 1 1)] ++ (ids.filter (· != u)).map fun j => some (.alias j)

/-- Every map over the four IDs, one entry per ID at most. -/
def allMaps : List DecisionMap :=
  ids.foldr (fun u acc => (choicesFor u).flatMap fun c => acc.map fun D =>
    match c with
    | none => D
    | some d => (u, d) :: D) [[]]

/-- Keys and alias targets scoped, entries compatible (no acyclicity asked). -/
def admissible (D : DecisionMap) : Bool :=
  D.all (fun e => D.scopedInB e.1 && match e.2 with
    | .alias j => D.scopedInB j
    | _ => true) && compatibleB natCtx D

/-- All sublists of a list, in order. -/
def sublists : List ID → List (List ID)
  | [] => [[]]
  | x :: xs => (sublists xs).flatMap fun l => [l, x :: l]

/-- **K1.** Every admissible map with every list of scoped columns: the store is built. -/
def k1Cases : List (DecisionMap × List ID) :=
  (allMaps.filter admissible).flatMap fun D =>
    ((sublists ids).filter fun vs => vs.all D.scopedInB).map fun vs => (D, vs)

#guard allMaps.length = 1296
#guard (allMaps.filter admissible).length = 85
#guard k1Cases.length = 932
#guard k1Cases.all fun (D, vs) => exactOK natCtx D vs

/-! ## K2: an unsatisfiable valid branch -/

/-- `x = 0` and `x ≥ 1` on one branch with an empty map. -/
def k2B : Branch := ⟨[], [(.prog [10], ⟨[(xId, 1)], 0, .eq⟩), (.prog [11], ⟨[(xId, -1)], 1, .le⟩)]⟩

theorem k2_valid : k2B.Valid natCtx where
  ws := DecisionMap.wellScoped_sound (by decide)
  compat := fun _ h => nomatch h
  refs := fun e he => by
    simp only [k2B, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact LinAtom.refsOK_spec (by decide)
  keys := by decide

/-- **K2.** The store is built (by the theorem, and by evaluation). -/
theorem k2_store : ∃ E, exactStore natCtx k2B.map k2B.clog.cols = some E :=
  exactStore_of_valid k2_valid

/-- **K2.** The reference solver at radius 2 and fuel 20 leaves it unresolved: one leaf, no model,
and no refusal for want of a store. (The box enumeration reports an empty interval as unknown, not
closed; a closer would refute it.) -/
theorem k2_unresolved :
    (exactStore natCtx k2B.map k2B.clog.cols).map
      (fun E => (solve (refSolver 2) 20 (E.atoms ++ k2B.clog.toAtoms)).map Leaf.isUnresolved) =
      some [true] := by
  decide +kernel

/-! ## K3: a column of pair type -/

/-- `x` is a pair. -/
def pairCtx : TypingCtx := fun p => if p = [0] then some (.data (.prod .nat .nat)) else some (.data .nat)

def k3B : Branch := ⟨[], [(.prog [10], ⟨[(xId, 1)], -1, .eq⟩)]⟩

/-- **K3.** Not valid: the reference has the wrong type code. -/
theorem k3_not_valid : ¬ k3B.Valid pairCtx := fun h => by
  have := (h.refs _ (List.mem_cons_self ..) xId (List.mem_cons_self ..)).2
  cases this

/-- **K3.** No store. -/
theorem k3_none : (exactStore pairCtx k3B.map k3B.clog.cols).isNone = true := by
  decide +kernel

/-- **K3.** In search the post is refused, with its reason, before any store is asked for. -/
theorem k3_refused :
    (searchP pairCtx (refSolver 3) 100 5 (KicsLean.N.L.guard (.prog [10])
      (.atom ⟨[(xId, 1)], -1, .eq⟩) .zero) 10).refused = [⟨.prog [10], .wrongType⟩] := by
  decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.StoreBuilt.k2_store' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms k2_store


end Cleap.Tests.StoreBuilt
