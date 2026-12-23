import Cleap.Tests.IndexedRounds
import Cleap.Tests.ExactStore

/-!
# The run theorem on a growing sibling (step U1, Z1)

doc/TASK-U1.md Z1. `zP n` is a choice between a branch whose frontier grows with program fuel (a
chain of `n` binary choices ending in a cut, so `2 ^ n` cut leaves) and the shallow joint solution
of `sib`, `2x = 8`, whose model `x = 4` lies outside the first boxes (radius 0 to 3).

* The program refines with fuel (`zR`), and every term has at most two children per branch
  (`z_branching`): the common branching bound of N3.
* The derivation is taken **once**, at fuel 0, and carried to every later term (`z_run`, by
  `run_witnessed`).
* The rounds of the reference schedule: no round is exhaustive, the node count grows with the
  stage, and the shallow witness is reported from stage 5 on (`z_stages`); the stream of eight
  rounds has it at 5, 6 and 7 (`z_stream_8`).
* **Z3**: an atom on a pair-typed column is refused, with its reason, at every one of ten stages
  (`z3_rounds`); a leaf whose exact store is not built is unresolved at every credit (`z3_label`,
  from `leafLabel_unbuilt`).
-/

namespace Cleap.Tests.RunTheorem

set_option synthInstance.maxSize 1024

open KicsLean
open KicsLean.Linear
open Cleap.Tests.Branch
open Cleap.Tests.Prune (pview)
open Cleap.Tests.LocalDiscovery (atom8 mem_of_view)
open Cleap.Tests.IndexedRounds (sview)

/-- The choice IDs of the growing branch are branch sites, as is `c6`. -/
def ctxZ : TypingCtx := fun p => if p = [20] ∨ p.head? = some 30 then some .branch else some (.data .nat)

/-- A chain of `n` binary choices, at IDs `[30, d], [30, d + 1], …`, ending in a cut. -/
def deepFrom : Nat → Nat → KicsLean.N.L
  | _, 0 => .cut
  | d, n + 1 => .choice (.prog [30, d]) [0, 0] fun _ => deepFrom (d + 1) n

def zAlts (n : Nat) : Nat → KicsLean.N.L := fun k =>
  if k = 0 then deepFrom 0 n else .guard g1 (.atom atom8) .zero

/-- The growing sibling beside the shallow solution. -/
def zP (n : Nat) : KicsLean.N.L := .choice c6 [0, 0] (zAlts n)

theorem deep_approx : ∀ (d n m : Nat), n ≤ m → KicsLean.N.L.Approx (deepFrom d n) (deepFrom d m)
  | d, 0, m, _ => .cut _
  | d, n + 1, m + 1, h => .choice fun _ => deep_approx (d + 1) n m (by omega)

/-- The program refines with fuel. -/
def zR : Refining KicsLean.N.L :=
  ⟨fun n _ => zP n, fun _ h => .choice fun k => by
    by_cases hk : k = 0
    · simp only [zAlts, hk, ite_true]; exact deep_approx 0 _ _ h
    · simp only [zAlts, hk, ite_false]; exact KicsLean.N.L.Approx.refl _⟩

/-! ## The common branching bound -/

theorem deep_branching (b : Branch) : ∀ (d n : Nat),
    (bchildren ctxZ b (KicsLean.N.L.bprobe b (deepFrom d n))).length ≤ 2
  | d, 0 => by simp [deepFrom, KicsLean.N.L.bprobe, bchildren]
  | d, n + 1 => by
    simp only [deepFrom, KicsLean.N.L.bprobe]
    split
    · simp [bchildren, branchMaps]
    · split
      · exact deep_branching b (d + 1) n
      · simp [bchildren]

/-- **The common bound** (N3's hypothesis, I5): at most two children per branch, at every fuel. -/
theorem z_branching (m : Nat) : BBranching ctxZ (zP m) 2 := by
  intro b
  show (bchildren ctxZ b (KicsLean.N.L.bprobe b (zP m))).length ≤ 2
  simp only [zP, KicsLean.N.L.bprobe]
  split
  · simp [bchildren, branchMaps]
  · split
    · rename_i k _
      by_cases hk : k = 0
      · simp only [zAlts, hk, ite_true]; exact deep_branching b 0 m
      · simp only [zAlts, hk, ite_false, KicsLean.N.L.bprobe]
        split
        · simp only [bchildren]; split <;> simp
        · split <;> simp [bchildren]
    · simp [bchildren]

/-! ## The derivation, at fuel 0 -/

theorem z_good : Completes.Good (β := Nat) (zP 0) := by
  refine KicsLean.N.L.Good.choice (Γ := []) trivial fun k a hk => ?_
  match k, hk with
  | 0, _ => exact .cut
  | 1, _ => exact .guard ⟨trivial, fun _ h => nomatch h⟩ .zero

theorem z_typed : TermTyping.Typed (β := Nat) ctxZ (zP 0) := by
  refine KicsLean.N.L.Typed.choice (fun k a hk => ?_) fun k => ?_
  · match k, hk with
    | 0, h => cases h; exact ⟨rfl, rfl⟩
    | 1, h => cases h; exact ⟨rfl, rfl⟩
  · by_cases hk : k = 0
    · simp only [zAlts, hk, ite_true, deepFrom]; exact .cut
    · simp only [zAlts, hk, ite_false]; exact .guard trivial .zero

def midB : Branch := ⟨[(c6, .ctor 1 0)], []⟩
def leafB : Branch := ⟨[(c6, .ctor 1 0)], [(g1, atom8)]⟩

theorem root_kids : (bchildren ctxZ Branch.root (KicsLean.N.L.bprobe Branch.root (zP 0))).map
    (fun b => (b.map, b.log)) = [([(c6, .ctor 0 0)], []), (midB.map, midB.log)] := by
  decide +kernel

theorem mid_kids : (bchildren ctxZ midB (KicsLean.N.L.bprobe midB (zP 0))).map
    (fun b => (b.map, b.log)) = [(leafB.map, leafB.log)] := by
  decide +kernel

theorem leaf_value : (match KicsLean.N.L.bprobe leafB (zP 0) with
    | .value v => v.toNat? | _ => none) = some 0 := by
  decide +kernel

theorem leaf_probe : KicsLean.N.L.bprobe leafB (zP 0) = .value .zero := by
  have h := leaf_value
  split at h
  · rename_i v hv
    rw [hv]
    cases v with
    | zero => rfl
    | succ n =>
      simp only [KicsLean.N.L.toNat?] at h
      obtain ⟨k, -, hk⟩ := Option.map_eq_some_iff.mp h
      exact absurd hk (Nat.succ_ne_zero k)
    | _ => cases h
  · cases h

theorem z_round : (searchP ctxZ (refSolver 4) 100 5 (zP 0) 10).candidates.map
    (fun c => (c.answer.branch.map, c.answer.branch.log,
      match c.label with | .witnessed m => some m | .unresolved => none)) =
    [(leafB.map, leafB.log, some [4])] := by
  decide +kernel

theorem exists_holding : ∃ σ, leafB.Holds ctxZ σ := by
  cases h : (searchP ctxZ (refSolver 4) 100 5 (zP 0) 10).candidates with
  | nil => have := z_round; rw [h] at this; cases this
  | cons c cs =>
    have hm : c ∈ (searchP ctxZ (refSolver 4) 100 5 (zP 0) 10).candidates := by
      rw [h]; exact List.mem_cons_self ..
    have := z_round
    rw [h] at this
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at this
    obtain ⟨⟨hmap, hlog, hl⟩, -⟩ := this
    have hb : c.answer.branch = leafB := by
      cases hc : c.answer.branch; rw [hc] at hmap hlog; simp only [leafB] at hmap hlog ⊢
      rw [hmap, hlog]
    cases hlab : c.label with
    | unresolved => rw [hlab] at hl; cases hl
    | witnessed m =>
      obtain ⟨σ, v, hH, -⟩ := searchP_witnessed (β := Nat) 10 z_good z_typed hm hlab
      exact ⟨σ, hb ▸ hH⟩

theorem z_derivation {σ : Valuation} (hH : leafB.Holds ctxZ σ) :
    JDerivation ctxZ (zR.run 0 Supply.root) σ 2 leafB .zero := by
  have hv0 := Branch.valid_root ctxZ
  have hm₁ : midB ∈ bchildren ctxZ Branch.root (BranchProbe.bprobe Branch.root (zP 0)) := by
    have := root_kids
    show midB ∈ bchildren ctxZ Branch.root (KicsLean.N.L.bprobe Branch.root (zP 0))
    generalize bchildren ctxZ Branch.root (KicsLean.N.L.bprobe Branch.root (zP 0)) = ls at this
    match ls, this with
    | [_, b₂], h =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at h
      cases b₂; simp only [midB] at h ⊢; rw [h.2.1, h.2.2]; simp
    | [], h => exact nomatch h
    | [_], h => simp at h
    | _ :: _ :: _ :: _, h => simp at h
  have hv₁ := bchildren_valid (β := Nat) z_good z_typed hv0 midB hm₁
  have hm₂ : leafB ∈ bchildren ctxZ midB (BranchProbe.bprobe midB (zP 0)) := mem_of_view mid_kids
  have hv₂ := bchildren_valid (β := Nat) z_good z_typed hv₁ leafB hm₂
  have h₀ : Branch.root.Holds ctxZ σ :=
    { coherent := hH.coherent, wellTyped := hH.wellTyped, sat := (fun _ h => nomatch h),
      atoms := AtomLog.true_nil σ }
  have h₁ : midB.Holds ctxZ σ :=
    { coherent := hH.coherent, wellTyped := hH.wellTyped, sat := hH.sat, atoms := AtomLog.true_nil σ }
  exact ⟨.step hv0 h₀ hm₁ (.step hv₁ h₁ hm₂ (.nil hv₂ hH)), leaf_probe⟩

theorem leaf_store : ∃ E, exactStore ctxZ leafB.map leafB.clog.cols = some E ∧
    checkModel (E.atoms ++ leafB.clog.toAtoms) [4] = true := by
  have hs : (exactStore ctxZ leafB.map leafB.clog.cols).map
      (fun E => checkModel (E.atoms ++ leafB.clog.toAtoms) [4]) = some true := by decide +kernel
  cases hE : exactStore ctxZ leafB.map leafB.clog.cols with
  | none => rw [hE] at hs; cases hs
  | some E =>
    rw [hE] at hs
    simp only [Option.map_some, Option.some.injEq] at hs
    exact ⟨E, rfl, hs⟩

/-! ## Z1 -/

/-- **Z1, the run theorem.** One derivation at fuel 0; from one stage on, every round of the
reference schedule (whose program fuel grows, so whose sibling frontier grows) witnesses it. -/
theorem z_run : ∃ σ J, ∀ j, J ≤ j → ∃ m, ⟨⟨.zero, leafB⟩, .witnessed m⟩ ∈
    (roundI ctxZ 5 (refSchedule fun _ => none) zR.run j).candidates ∧ leafB.Holds ctxZ σ := by
  obtain ⟨σ, hH⟩ := exists_holding
  obtain ⟨E, hE, hm⟩ := leaf_store
  exact ⟨σ, run_witnessed (β := Nat) ctxZ (fun _ => none) 5 zR (n := 0) (A := 2)
    (fun m _ => z_branching m) (z_derivation hH) rfl hE (checkModel_sound hm)⟩

/-- **Z1, the rounds.** Stages 0 to 7: never exhaustive, the nodes grow with the stage, and the
shallow witness (`[4]`) from stage 5 on. At stage 2 the growing branch takes the four nodes
before the leaf is reached (unlike `sib`, whose sibling stays one cut); at stages 3 and 4 the leaf
is unresolved (the box misses `x = 4`, then the credit, 16, does not reach it). -/
theorem z_stages : (List.range 8).map (fun j =>
    let r := roundI ctxZ 5 (refSchedule fun _ => none) zR.run j
    (r.exhaustive, r.nodes, r.candidates.map fun c =>
      match c.label with | .witnessed m => some m | .unresolved => none)) =
    [(false, 1, []), (false, 2, []), (false, 4, []), (false, 8, [none]), (false, 16, [none]),
     (false, 32, [some [4]]), (false, 64, [some [4]]), (false, 128, [some [4]])] := by
  decide +kernel

/-- **Z1, the stream** of eight rounds, stopping off. -/
theorem z_stream_8 :
    sview (searchIStages ctxZ 5 (refSchedule fun _ => none) false zR.run (List.range 8)
      IRounds.start) = [(5, 32, 1, [4]), (6, 64, 1, [4]), (7, 128, 1, [4])] := by
  decide +kernel

/-! ## Z3: a column the exact store cannot take -/

/-- `x` (`.prog [0]`) is a pair. -/
def pairCtxZ : TypingCtx := fun p => if p = [0] then some (.data (.prod .nat .nat)) else some (.data .nat)

/-- An atom on the pair-typed `x`. -/
def pz : KicsLean.N.L := .guard g1 (.atom (eqC Cleap.Tests.Constrained.xId 4)) .zero

def pzR : Refining KicsLean.N.L := ⟨fun _ _ => pz, fun _ _ => KicsLean.N.L.Approx.refl pz⟩

/-- **Z3, the run.** Ten rounds of the reference schedule, credit up to 512: no candidate at any
stage, the post refused with its reason (a wrong type code), no round exhaustive. -/
theorem z3_rounds : (List.range 10).map (fun j =>
    let r := roundI pairCtxZ 5 (refSchedule fun _ => none) pzR.run j
    (r.candidates.length, r.refused, r.exhaustive)) =
    (List.range 10).map (fun _ => (0, [⟨g1, .wrongType⟩], false)) := by
  decide +kernel

/-- **Z3, the label.** A branch that did log an atom on a column whose store is not built (here
`positive`'s map, whose `x` is a pair under `pairCtxZ`) is unresolved at every credit. -/
theorem z3_label (solver : List Atom → Verdict) (credit : Nat) :
    leafLabel pairCtxZ solver credit
      ⟨Cleap.Tests.ExactStore.posMap, [(g1, eqC Cleap.Tests.Constrained.xId 1)]⟩ =
      some .unresolved :=
  leafLabel_unbuilt pairCtxZ solver credit rfl (Option.isNone_iff_eq_none.mp (by decide +kernel))

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.RunTheorem.z_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms z_run

end Cleap.Tests.RunTheorem
