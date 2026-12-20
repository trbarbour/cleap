import Cleap.Bridge.PairEnvKit
import Cleap.Bridge.PeanoBridge
import Cleap.Bridge.PairOutside

/-!
# Cleap.Bridge.PairEnvGuardTests: the guard as a third reader, on examples (steps V9.1, V9.2)

doc/TASK-V9.md L2–L5. Every `SourceLevel` here is proved by L1
(`Cleap.Bridge.PairEnvGuard.SourceLevel.env_guard_rule`), applied by hand.

* **L2** (`guardQ_source`, `guardQ_answers`): `let x := free; let y := free; (x =:= 0) &> (x, y)`
  over Peano numbers, by L1: its observations are the pairs `(0, j)`.
* **L3** (`three_readers`, `l3_pairwise`, `l3_none`, `l3_no_merge`): three readers whose
  requirements are `x = 0`, `y = 0` and `x ≠ y`. Each two of them have a common witness; the three
  have none, so the guarded pair has no answer, and L1's joint premise `MergeExt3` fails, at the
  three named witnesses.
* **L4** (`l4_independent`): for `guardQ`, a witness of the guard alone (`x = 0`) and a witness of
  the fields alone (`x = 1`) exist; the pair `(1, j)` they would claim together is neither an
  observation nor an answer. `guard_rule`'s premise refuses the shape (`l4_guard_rule_refused`).
* **L5** (`l5_antidiagonal`, `l5_refused`): a choice between `(0, 0)` and `(1, 1)` pushed into the
  fields at **one** shared ID, with the second field's table reversed, answers the anti-diagonal;
  it fails `SourceLevel` against the source, with `(0, 1)` named (W8).
-/

namespace Cleap.Bridge.PairEnvGuardTests

open KicsLean
open Cleap.Source (Obs Val Ty Tm Total Derives Env Ctx Var)
open Cleap.Bridge.PairComplete (rootOf)
open Cleap.Bridge.PairSourceLemma
open Cleap.Bridge.PairFrame
open Cleap.Bridge.PairEnv
open Cleap.Bridge.PairEnvGuard
open Cleap.Bridge.PairEnvKit
open Cleap.Std (N)

/-! ## L2: `x =:= 0 &> (x, y)` -/

/-- **L2's query.** -/
@[logic] def guardQ : N × N :=
  let x : N := free
  let y : N := free
  (x =:= N.zero) &> (x, y)

/-- The reader's term. -/
theorem x1_guardQ : source% guardQ =
    (lets (.snoc (.snoc .nil .free) .free)
      (.guard (.eq (.var (.there .here)) .nzero) (.pair (.var (.there .here)) (.var .here))) :
      Tm [] (.pair .nat .nat)) := rfl

/-- The two holes. -/
abbrev hx : Cleap.Std.N.L := Cleap.Std.N.L.hole (.prog [0])
abbrev hy : Cleap.Std.N.L := Cleap.Std.N.L.hole (.prog [1])

/-- **W6.** The generated lift is the guarded pair at every fuel. -/
theorem guardQ_root (n : Nat) :
    guardQ.L n Supply.root = .guard (.prog [2]) (.bind [(.prog [0], .ctor 0 0)]) (.mk hx hy) := by
  cases n <;> rfl

/-- The realisation of `x` and `y` by the holes on `[0]` and `[1]`. -/
def gR : Real (.snoc (.snoc .nil (.free : Tm [] .nat)) (.free : Tm [.nat] .nat)) :=
  .free (α := Cleap.Std.N.L) (.free (α := Cleap.Std.N.L) .nil [0]) [1]

/-- The protected set: the shared roots. -/
abbrev gX : Roots := [[0], [1]]

/-- **L2, by L1.** The guard is a reader of the realisation, with the guard's site `[2]` as its
private root; every reader keeps the valuation, stated as `extAgree gX` for the three-way merge. -/
theorem guardQ_source : SourceLevel guardQ.ctx (source% guardQ) Faithful.enc guardQ.L :=
  SourceLevel.env_guard_rule (A := fun _ => hx) (B := fun _ => hy)
    (g := fun _ => .prog [2]) (C := fun _ => .bind [(.prog [0], .ctor 0 0)]) guardQ_root
    (.snoc (.snoc .nil .free) .free) _ _ _ (fun _ => gR.env) (extAgree gX) (extAgree gX)
    (hbs_of gR) (fun ρ _ _ hb _ _ _ => hbc_of gR (by decide) (by decide) ρ hb)
    (gS_of (GS.var_const const_n_zero fun _ => rfl))
    (sA_of (FS.var fun _ => rfl)) (sA_of (FS.var fun _ => rfl))
    (gAgree_of (GC.var_const const_n_zero fun _ => rfl))
    (cAgree_of (FC.agree (FC.var fun _ => rfl))) (cAgree_of (FC.agree (FC.var fun _ => rfl)))
    (MergeExt3.of_reads (fun _ => [[2]]) (fun _ => []) (fun _ => [])
      (fun _ => readsG_bind (K := gX ++ [[2]]) ⟨by decide, trivial, trivial⟩)
      (fun _ => reads_hole (K := gX ++ []) (by decide))
      (fun _ => reads_hole (K := gX ++ []) (by decide))
      (fun _ p h => (by decide : ∀ p, p ∈ ([[2]] : Roots) → p ∉ gX) p h)
      (fun _ p h => (by decide : ∀ p, p ∈ ([] : Roots) → p ∉ gX) p h)
      (fun _ p h => (by decide : ∀ p, p ∈ ([[2]] : Roots) → p ∉ ([] : Roots)) p h)
      (fun _ p h => (by decide : ∀ p, p ∈ ([[2]] : Roots) → p ∉ ([] : Roots)) p h)
      (fun _ p h => (by decide : ∀ p, p ∈ ([] : Roots) → p ∉ ([] : Roots)) p h)
      (MonoG.const _ _) (Mono.const _ _) (Mono.const _ _))

/-- The observations of `x =:= 0 &> (x, y)`: the first position is `0`. -/
theorem obs_guardQ (u v : N) : Obs (source% guardQ) (Faithful.enc (u, v)) ↔ u = .zero := by
  show Obs (source% guardQ) (.pair (Faithful.enc u) (Faithful.enc v)) ↔ _
  rw [x1_guardQ, obs_lets_guard_pair_iff]
  constructor
  · rintro ⟨-, -, (_ | ⟨wy, _ | ⟨wx, ⟨⟩⟩⟩), -, dc, d₁, -⟩
    obtain ⟨w, hw, dx, dz⟩ := Derives.eq_one_iff.mp dc
    have e₁ : w = .nzero := hw.le_eq (Derives.nzero_iff.mp dz)
    subst e₁
    have e₂ : Val.nzero = wx := (Cleap.Source.Total.nzero).le_eq (Derives.var_iff.mp dx)
    subst e₂
    have e₃ : Faithful.enc u = Val.nzero := (Faithful.total u).le_eq (Derives.var_iff.mp d₁)
    exact Faithful.injective (a := .nat) (e₃.trans (rfl : Val.nzero = Faithful.enc N.zero))
  · rintro rfl
    refine ⟨Faithful.total _, Faithful.total v, .cons (Faithful.enc v) (.cons .nzero .nil),
      ⟨⟨trivial, .free⟩, .free⟩, ?_, .var (Cleap.Source.Le.refl _), .var (Cleap.Source.Le.refl _)⟩
    exact Derives.eq_one_iff.mpr ⟨.nzero, .nzero, .var (Cleap.Source.Le.refl _), .nzero⟩

/-- **L2.** The answers of `guardQ` are the pairs `(0, j)`. -/
theorem guardQ_answers (u v : N) : answers guardQ.ctx guardQ.L (u, v) ↔ u = .zero := by
  rw [← guardQ_source, obs_guardQ]

/-! ## L3: three readers, each two jointly satisfiable, all three not -/

/-- The brief's check: three Boolean requirements, pairwise feasible, jointly impossible. -/
theorem three_readers :
    (∃ x y : Bool, x = false ∧ y = false) ∧ (∃ x y : Bool, x = false ∧ x ≠ y) ∧
    (∃ x y : Bool, y = false ∧ x ≠ y) ∧ ¬ (∃ x y : Bool, x = false ∧ y = false ∧ x ≠ y) := by
  refine ⟨⟨false, false, rfl, rfl⟩, ⟨false, true, rfl, by decide⟩, ⟨true, false, rfl, by decide⟩, ?_⟩
  rintro ⟨x, y, rfl, rfl, h⟩; exact h rfl

open Cleap.Bridge.PairEnvTests (S3 σbits σbits_ok)

/-- The guard: `x = 0`, `x` on root `[0]`. -/
def c3G : Constraint := .bind [(.prog [0], .ctor 0 0)]

/-- The first field: `true` when `y = 0`, `y` on root `[1]`. -/
def c3A : KicsLean.Bool.L := .guard (.prog [5]) (.bind [(.prog [1], .ctor 0 0)]) .true

/-- The second field: `true` when `x ≠ y`, by a case on `x`. -/
def c3B : KicsLean.Bool.L :=
  .choice (.prog [0]) [0, 0] fun
    | 0 => .guard (.prog [6]) (.bind [(.prog [1], .ctor 1 0)]) .true
    | 1 => .guard (.prog [6]) (.bind [(.prog [1], .ctor 0 0)]) .true
    | _ => .fail

/-- L3's program: the guard in front of the two fields, at every fuel. -/
def c3P : Program (Prod.L KicsLean.Bool.L KicsLean.Bool.L) :=
  fun _ _ => .guard (.prog [2]) c3G (.mk c3A c3B)

/-- **L3.** Each two readers have a common witness (at `x, y = 0, 0`, `0, 1`, `1, 0`). -/
theorem l3_pairwise :
    (c3G.holds (σbits false false false) = true ∧ Instance (σbits false false false) c3A true) ∧
    (c3G.holds (σbits false true false) = true ∧ Instance (σbits false true false) c3B true) ∧
    (Instance (σbits true false false) c3A true ∧ Instance (σbits true false false) c3B true) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

theorem ctorIs_eq {g : GTerm} {k a : Nat} (h : g.ctorIs k a = true) : g.index = k ∧ g.arity = a := by
  simp only [GTerm.ctorIs, Bool.and_eq_true, beq_iff_eq] at h; exact h

/-- **L3.** No valuation satisfies the three readers. -/
theorem l3_joint_none (σ : Valuation) :
    ¬ (c3G.holds σ = true ∧ Instance σ c3A true ∧ Instance σ c3B true) := by
  rintro ⟨hg, ha, hb⟩
  have h0 := ctorIs_eq ((holds_single σ _ _).mp hg)
  have ha' : (Constraint.bind [(.prog [1], .ctor 0 0)]).gate σ (Sem.value Bool.true) = .value true := ha
  have h1 := ctorIs_eq ((holds_single σ _ _).mp (Constraint.gate_value ha').1)
  have hch : choose σ (.prog [0]) [0, 0] = some 0 := by
    unfold choose; rw [h0.1, h0.2]; rfl
  have hb' : KicsLean.Bool.L.sem σ c3B = .value true := hb
  simp only [c3B, KicsLean.Bool.L.sem, hch] at hb'
  have h1' := ctorIs_eq ((holds_single σ _ _).mp (Constraint.gate_value hb').1)
  rw [h1.1] at h1'; exact absurd h1'.1 (by decide)

/-- **L3.** The guarded pair has no answer. -/
theorem l3_none (p : Bool × Bool) : ¬ answers S3 c3P p := by
  obtain ⟨u, v⟩ := p
  rw [answers_guard_mk_iff (g := fun _ => .prog [2]) (C := fun _ => c3G) (A := fun _ => c3A)
    (B := fun _ => c3B) (fun _ => rfl)]
  rintro ⟨_, σ, -, hg, ha, hb⟩
  have hu : u = true := by
    have ha' : (Constraint.bind [(.prog [1], .ctor 0 0)]).gate σ (Sem.value Bool.true) = .value u := ha
    have := (Constraint.gate_value ha').2; cases this; rfl
  subst hu
  have hv : v = true := by
    have hb' : KicsLean.Bool.L.sem σ c3B = .value v := hb
    have h0 := ctorIs_eq ((holds_single σ _ _).mp hg)
    have hch : choose σ (.prog [0]) [0, 0] = some 0 := by
      unfold choose; rw [h0.1, h0.2]; rfl
    simp only [c3B, KicsLean.Bool.L.sem, hch] at hb'
    have := (Constraint.gate_value hb').2; cases this; rfl
  subst hv
  exact l3_joint_none σ ⟨hg, ha, hb⟩

/-- **L3, where L1's joint premise fails.** At the realisation `σbits 0 0 0`, the guard's witness
`σbits 0 0 0`, the first field's `σbits 0 0 0` and the second field's `σbits 0 1 0` meet every
hypothesis of `MergeExt3` (for `extAny`, which asks nothing of the extensions); its conclusion, one
valuation for all three, has no instance. -/
theorem l3_no_merge :
    ¬ MergeExt3 (β₁ := Bool) (β₂ := Bool) S3 extAny extAny (fun _ => c3G) (fun _ => c3A)
      (fun _ => c3B) := by
  intro h
  obtain ⟨_, σ, -, hg, ha, hb⟩ := h 0 (σbits false false false) 0 (σbits false false false) 0
    (σbits false false false) true 0 (σbits false true false) true (σbits_ok _ _ _)
    (σbits_ok _ _ _) (σbits_ok _ _ _) (σbits_ok _ _ _) trivial trivial trivial rfl rfl rfl
  exact l3_joint_none σ ⟨hg, ha, hb⟩

/-! ## L4: an independent witness for the guard -/

/-- A valuation for `guardQ`: `x` on `[0]`, `y` on `[1]`. -/
def σg (u v : N) : Valuation :=
  Valuation.ofRoots (upd (upd (base guardQ.ctx) [0] (gr (α := Cleap.Std.N.L) u)) [1]
    (gr (α := Cleap.Std.N.L) v))

theorem σg_ok (u v : N) : OK guardQ.ctx (σg u v) :=
  ok_ofRoots (rootsTyped_upd (rootsTyped_upd (rootsTyped_base _) (by decide)
    (HoleScalar.gr_matches (α := Cleap.Std.N.L) u)) (by decide)
    (HoleScalar.gr_matches (α := Cleap.Std.N.L) v))

/-- **L4.** The guard alone has a witness (`x = 0`), the fields alone have one (`x = 1`); the pair
`(1, j)` the second would claim is neither an observation nor an answer. -/
theorem l4_independent (j : N) :
    (Constraint.bind [(.prog [0], .ctor 0 0)]).holds (σg .zero j) = true ∧
    (Instance (σg (.succ .zero) j) hx (.succ .zero) ∧ Instance (σg (.succ .zero) j) hy j) ∧
    ¬ Obs (source% guardQ) (Faithful.enc ((N.succ .zero, j) : N × N)) ∧
    ¬ answers guardQ.ctx guardQ.L ((N.succ .zero, j) : N × N) := by
  refine ⟨rfl, ⟨HoleScalar.inst_hole _ _ _ rfl, HoleScalar.inst_hole _ _ _ rfl⟩, ?_, ?_⟩
  · rw [obs_guardQ]; exact fun h => nomatch h
  · rw [guardQ_answers]; exact fun h => nomatch h

theorem ofRoots_root {f g : List Nat → GTerm} : ∀ (i : ID), f (rootOf i) = g (rootOf i) →
    Valuation.ofRoots f i = Valuation.ofRoots g i
  | .prog _, h => h
  | .arg t i, h => by
    show ((Valuation.ofRoots f i).args[t]?).getD _ = ((Valuation.ofRoots g i).args[t]?).getD _
    rw [ofRoots_root i h]

/-- **L4.** `guard_rule`'s premise refuses the shape: every read set of the fields contains the
guard's root `[0]`, so no guard support is disjoint from it. -/
theorem l4_guard_rule_refused (K KQ : Roots) (hK : PairComplete.bsupp K [(.prog [0], .ctor 0 0)])
    (hQ : Reads guardQ.ctx KQ (Prod.L.mk hx hy)) : ¬ ∀ p, p ∈ KQ → p ∉ K := by
  intro hd
  have h0 : [0] ∉ KQ := fun h => hd _ h hK.1
  have ha : AgreeRoots KQ (σg .zero .zero) (σg (.succ .zero) .zero) := by
    intro i hi
    refine ofRoots_root i ?_
    have hne : rootOf i ≠ [0] := fun e => h0 (e ▸ hi)
    show upd (upd _ [0] _) [1] _ (rootOf i) = upd (upd _ [0] _) [1] _ (rootOf i)
    unfold upd
    rw [if_neg hne, if_neg hne]
  have e := hQ _ _ (σg_ok _ _) (σg_ok _ _) ha
  have i₀ : Instance (σg .zero .zero) (Prod.L.mk hx hy) ((N.zero, N.zero) : N × N) :=
    (Cleap.Std.ProdJoint.joint_instance _ _ _ _ _).2
      ⟨HoleScalar.inst_hole _ _ _ rfl, HoleScalar.inst_hole _ _ _ rfl⟩
  have i₁ : Instance (σg (.succ .zero) .zero) (Prod.L.mk hx hy) ((N.succ .zero, N.zero) : N × N) :=
    (Cleap.Std.ProdJoint.joint_instance _ _ _ _ _).2
      ⟨HoleScalar.inst_hole _ _ _ rfl, HoleScalar.inst_hole _ _ _ rfl⟩
  have : Sem.value ((N.zero, N.zero) : N × N) = Sem.value (N.succ .zero, N.zero) :=
    i₀.symm.trans (e.trans i₁)
  cases this

/-! ## L5: a choice pushed into the fields, one table reversed -/

open Cleap.Bridge.PairOutside (SB ok_SB c4Tm c4_obs bitAt bitAt_inst)
open Cleap.Bridge.PairEnvTests (bitG)

/-- A bit chosen at root `i` with the table reversed: `true` on the left, `false` on the right. -/
def bitRev (i : List Nat) : KicsLean.Bool.L :=
  .choice (.prog i) [0, 0] fun | 0 => .true | 1 => .false | _ => .fail

/-- The choice of `(0, 0) ? (1, 1)` pushed into the fields at the one shared root `[0]`, the
second field's alternatives in reverse order. -/
def c5Rev : Program (Prod.L KicsLean.Bool.L KicsLean.Bool.L) :=
  fun _ _ => .mk (bitAt [0]) (bitRev [0])

theorem bitRev_inst {σ : Valuation} {i : List Nat} {u : Bool} (h : Instance σ (bitRev i) u) :
    σ (.prog i) = bitG (!u) := by
  have h' : KicsLean.Bool.L.sem σ (bitRev i) = .value u := h
  simp only [bitRev, KicsLean.Bool.L.sem] at h'
  split at h'
  · rename_i k hk
    unfold choose at hk
    split at hk
    · rename_i hs
      cases hk
      revert hs h'
      cases σ (.prog i) with
      | app k args =>
        intro hs
        match k, args, hs with
        | 0, [], _ => intro h; cases h; rfl
        | 1, [], _ => intro h; cases h; rfl
        | 0, _ :: _, hs => cases hs
        | 1, _ :: _, hs => cases hs
        | _ + 2, _, hs => cases hs
    · cases hk
  · cases h'

/-- **L5.** The answers are the anti-diagonal. -/
theorem l5_antidiagonal (u v : Bool) : answers SB c5Rev (u, v) ↔ u ≠ v := by
  rw [answers_mk_iff (A := fun _ => bitAt [0]) (B := fun _ => bitRev [0]) (fun _ => rfl)]
  constructor
  · rintro ⟨_, σ, _, _, iu, iv⟩
    have e := (bitAt_inst iu).symm.trans (bitRev_inst iv)
    cases u <;> cases v <;> first | decide | cases e
  · intro h
    refine ⟨0, Valuation.ofRoots fun _ => bitG u, (ok_SB _).1, (ok_SB _).2, ?_, ?_⟩ <;>
      cases u <;> cases v <;> first | rfl | exact absurd rfl h

/-- **L5, the discriminator.** The reversed table answers `(0, 1)`, which the source does not
observe: it fails `SourceLevel` (W8: a distributed choice keeps the order of alternatives). -/
theorem l5_refused : answers SB c5Rev (false, true) ∧
    ¬ Obs c4Tm (Faithful.enc ((false, true) : Bool × Bool)) ∧
    ¬ SourceLevel SB c4Tm Faithful.enc c5Rev := by
  have ha : answers SB c5Rev (false, true) := (l5_antidiagonal _ _).mpr (by decide)
  have hn : ¬ Obs c4Tm (Faithful.enc ((false, true) : Bool × Bool)) := by rw [c4_obs]; decide
  exact ⟨ha, hn, fun h => hn ((h _).mpr ha)⟩

end Cleap.Bridge.PairEnvGuardTests

/-! ## Axioms (pinned; M4) -/

/-- info: 'Cleap.Bridge.PairEnvGuardTests.guardQ_source' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.PairEnvGuardTests.guardQ_source
/-- info: 'Cleap.Bridge.PairEnvGuardTests.guardQ_answers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.PairEnvGuardTests.guardQ_answers
/-- info: 'Cleap.Bridge.PairEnvGuardTests.three_readers' does not depend on any axioms -/
#guard_msgs in #print axioms Cleap.Bridge.PairEnvGuardTests.three_readers
/-- info: 'Cleap.Bridge.PairEnvGuardTests.l3_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.PairEnvGuardTests.l3_none
/-- info: 'Cleap.Bridge.PairEnvGuardTests.l3_no_merge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.PairEnvGuardTests.l3_no_merge
/-- info: 'Cleap.Bridge.PairEnvGuardTests.l4_independent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.PairEnvGuardTests.l4_independent
/-- info: 'Cleap.Bridge.PairEnvGuardTests.l4_guard_rule_refused' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.PairEnvGuardTests.l4_guard_rule_refused
/-- info: 'Cleap.Bridge.PairEnvGuardTests.l5_refused' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.PairEnvGuardTests.l5_refused
