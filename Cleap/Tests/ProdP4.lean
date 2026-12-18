import Cleap.Std.ProdStep
import Cleap.Std.ProdModel

/-!
# Tests of step P4: a pair result, one step of simulation, and a common model

doc/TASK-P4.md. Every product here is built by hand from the owner's `Prod.L`
(`Cleap.Std.Prod`); no instance of a runtime class is added for it.

* **P4.0.** B1, the hazard: a number hole and a pair hole at one root, which the probe returns as
  a value and no valuation can give a joint instance. B6, the control: two fields guarded by
  `x = 0` and `x = 1`.
* **P4.1.** B2, B3 at number fields; E3, `(zero, failed)`.
* **P4.2.** B4, B5 at number fields and at a field that is itself a pair hole; E1, E2.
* E4: P3's I6 and I7 (`Cleap.Std.ProdJoint`) are restated unchanged.
-/

namespace Cleap.Tests.ProdP4

open KicsLean DecisionMap Cleap.Std.ProdJoint Cleap.Std.ProdStep Cleap.Std.ProdModel

/-! ## P4.0, B1: the hazard -/

/-- The root both holes read. -/
def i : ID := .prog [0]

/-- A number hole and a pair hole at one root. -/
def raw : Prod.L N.L (Prod.L N.L N.L) := .mk (.hole i) (.hole i)

/-- **B1.** No ground term decodes both as a number and as a pair of numbers. -/
theorem no_common (g : GTerm) :
    ¬ ((N.L.decode g).isSome ∧ (decodePair N.L N.L g).isSome) := by
  rintro ⟨hn, hp⟩
  match g, hn, hp with
  | .app 0 [], _, hp => simp [decodePair] at hp
  | .app 1 [_], _, hp => simp [decodePair] at hp

/-- **B1.** The probe returns `raw` itself as a value under the empty map. -/
theorem raw_probe : Prod.L.probe [] raw = .value raw := rfl

/-- The meaning of `raw`'s second field, a pair hole. `Prod.L` has no `Semantics` instance (F8),
so the meaning of the nested pair `raw` is stated field by field: its first field is a number,
its second a pair (`ProdJoint.sem` at `N.L × N.L`). -/
theorem raw_fields (σ : Valuation) :
    N.L.sem σ (.hole i) = .ofOption (N.L.decode (σ i)) ∧
    sem σ (Prod.L.hole i : Prod.L N.L N.L) = .ofOption (decodePair N.L N.L (σ i)) :=
  ⟨rfl, rfl⟩

/-- **B1, hence.** Under no valuation do both fields of `raw` have an instance: `raw` has no
joint instance, coherent or not. -/
theorem raw_no_joint (σ : Valuation) (u : Nat) (w : Nat × Nat) :
    ¬ (N.L.sem σ (.hole i) = .value u ∧ sem σ (Prod.L.hole i : Prod.L N.L N.L) = .value w) := by
  rintro ⟨hu, hw⟩
  rw [(raw_fields σ).1] at hu
  rw [(raw_fields σ).2] at hw
  apply no_common (σ i)
  constructor
  · cases h : N.L.decode (σ i) <;> rw [h] at hu <;> simp_all [Sem.ofOption]
  · cases h : decodePair N.L N.L (σ i) <;> rw [h] at hw <;> simp_all [Sem.ofOption]

/-! ## P4.0, B6: the guarded control

`apart` (P3's I6): the first field is `false` under `x = 0`, the second `true` under `x = 1`. -/

theorem guardedAt_probe {D : DecisionMap} {g k : Nat} {v a : KicsLean.Bool.L}
    (h : Normalize.probe D (guardedAt g k v) = .value a) :
    checkConstraint D (.bind [(xB, .ctor k 0)]) = .ok := by
  have h' : Bool.L.probe D (.guard (.prog [g]) (.bind [(xB, .ctor k 0)]) v) = .value a := h
  simp only [Bool.L.probe] at h'
  split at h' <;> first | assumption | cases h'

theorem guard_scoped (k : Nat) : (Constraint.bind [(xB, .ctor k 0)]).Scoped [] := by
  simp [Constraint.Scoped, BindsScoped, xB, InScope]

/-- **B6.** Under no well-scoped map does `apart`'s probe give a value: a value would need both
guards checked `ok`, so `D`'s model would make `x` both `0` and `1`. B4's premise fails. -/
theorem apart_never_value {D : DecisionMap} (hD : D.WellScoped) (a : Prod.L KicsLean.Bool.L KicsLean.Bool.L) :
    Prod.L.probe D apart ≠ .value a := by
  intro h
  rw [apart, probe_mk] at h
  obtain ⟨_, _, h₁, h₂, _⟩ := Probe.seq2_value h
  have hm := hD.models (model_spec hD).1 (model_spec hD).2
  have c₁ := checkConstraint_ok_holds hm (guardedAt_probe h₁) (guard_scoped 0) (ScopeSat.nil _)
  have c₂ := checkConstraint_ok_holds hm (guardedAt_probe h₂) (guard_scoped 1) (ScopeSat.nil _)
  simp only [Constraint.holds, satB, List.all_cons, List.all_nil, Decision.holds,
    Bool.and_true] at c₁ c₂
  exact ctorIs_both c₁ c₂

/-- **B6.** And B3 never reaches a value: no valuation gives `apart` a joint meaning, so B3's
premise never holds (P3's `apart_no_pair`), in either order of exposure. -/
theorem apart_no_step (σ : Valuation) (p : Bool × Bool) :
    sem σ apart ≠ .value p ∧ semSndFirst σ apart ≠ .value p :=
  ⟨apart_no_pair σ p, apart_no_pair_sndFirst σ p⟩

/-! ## P4.1, B2: the equations at number fields -/

/-- The five outcomes of the left field, on hand-built number fields. -/
example (D : DecisionMap) (b : N.L) : Prod.L.probe D (Prod.L.mk N.L.zero b) =
    (N.L.probe D b).map (Prod.L.mk .zero) := probe_mk_value b rfl
example (D : DecisionMap) (b : N.L) : Prod.L.probe D (Prod.L.mk N.L.fail b) = .fail :=
  probe_mk_fail b rfl
example (D : DecisionMap) (b : N.L) : Prod.L.probe D (Prod.L.mk N.L.cut b) = .cut :=
  probe_mk_cut b rfl

/-- A choice at an undecided root: demand. -/
def coinAt (r : Nat) : N.L := .choice (.prog [r]) [0, 0] fun k => if k = 0 then .zero else .succ .zero

theorem b2_need (b : N.L) : Prod.L.probe [] (Prod.L.mk (coinAt 5) b) = .need (.prog [5]) [0, 0] :=
  probe_mk_need b rfl

theorem b2_need_children (b : N.L) :
    children [] (Prod.L.probe [] (Prod.L.mk (coinAt 5) b)) =
      [[(.prog [5], .ctor 0 0)], [(.prog [5], .ctor 1 0)]] := by
  rw [b2_need]; rfl

/-- A guard whose binding is missing: assumption. -/
def guardedN : N.L := .guard (.prog [9]) (.bind [(.prog [7], .ctor 0 0)]) .zero

theorem b2_assume (b : N.L) :
    Prod.L.probe [] (Prod.L.mk guardedN b) = .assume (.prog [7]) [(.prog [7], .ctor 0 0)] :=
  probe_mk_assume b rfl

/-- After the left field is a value, the right field's demand is the pair's, at the same map. -/
theorem b2_right_need :
    children [] (Prod.L.probe [] (Prod.L.mk N.L.zero (coinAt 5))) =
      [[(.prog [5], .ctor 0 0)], [(.prog [5], .ctor 1 0)]] := by
  rw [children_mk_value _ rfl]; rfl

/-! ## P4.1, B3 at number fields -/

/-- **B3** for pairs of number fields: one step along a valuation. -/
theorem b3_N {D : DecisionMap} {σ : Valuation} {t : Prod.L N.L N.L} (ht : Good [] t)
    (hD : D.WellScoped) (hc : Coherent σ) (hs : σ ⊨ D) {p : Nat × Nat}
    (h : sem σ t = .value p) :
    (∃ a, Prod.L.probe D t = .value a) ∨
    ∃ D', D' ∈ children D (Prod.L.probe D t) ∧ D'.WellScoped ∧ (σ ⊨ D') ∧ sem σ t = .value p :=
  one_step holeComplete_N holeComplete_N ht hD hc hs h

/-- The pair `(coin, coin')` over two roots, good at the empty scope. -/
def twoCoins : Prod.L N.L N.L := .mk (coinAt 5) (coinAt 6)

theorem twoCoins_good : Good [] twoCoins := by
  refine .mk ?_ ?_ <;>
  · refine N.L.Good.choice trivial fun k a h => ?_
    match k, h with
    | 0, _ => exact N.L.Good.zero
    | 1, _ => exact N.L.Good.succ N.L.Good.zero

/-- The valuation `5 ↦ 1, 6 ↦ 0`. -/
def σ10 : Valuation := Valuation.ofRoots fun p =>
  if p = [5] then .app 1 [] else .app 0 []

theorem twoCoins_sem : sem σ10 twoCoins = .value (1, 0) := by decide +kernel

theorem twoCoins_first : Prod.L.probe [] twoCoins = .need (.prog [5]) [0, 0] := by rfl

/-- B3 at the root of `twoCoins`: the left field's demand; its child along `σ10` decides the
left coin `1`, and the right coin is not yet read. -/
theorem twoCoins_step :
    ∃ D', D' ∈ children [] (Prod.L.probe [] twoCoins) ∧ D'.WellScoped ∧ (σ10 ⊨ D') := by
  rcases b3_N twoCoins_good DecisionMap.wellScoped_nil (Valuation.ofRoots_coherent _)
    (fun _ h => by cases h) twoCoins_sem with ⟨a, ha⟩ | ⟨D', h₁, h₂, h₃, _⟩
  · rw [twoCoins_first] at ha; cases ha
  · exact ⟨D', h₁, h₂, h₃⟩

/-- The child is the left coin's branch `1`, and at it the right coin asks for its own root at
the same map (checked by the kernel). -/
theorem twoCoins_second :
    (match Prod.L.probe [(.prog [5], .ctor 1 0)] twoCoins with
     | .need j ars => decide (j = .prog [6] ∧ ars = [0, 0])
     | _ => false) = true := by decide +kernel

/-- A pair hole in the hole case: decided to a pair whose fields are numbers. -/
theorem b3_hole :
    Prod.L.probe [(.prog [3], .ctor 0 2)] (Prod.L.hole (.prog [3]) : Prod.L N.L N.L) =
      .value (.mk (.hole (.arg 0 (.prog [3]))) (.hole (.arg 1 (.prog [3])))) := rfl

/-! ## P4.1, E3: `(zero, failed)` -/

/-- The pair of a number and a failure. -/
def zeroFailed : Prod.L N.L N.L := .mk .zero .fail

/-- **E3.** No total instance under any valuation. -/
theorem e3_no_instance (σ : Valuation) (p : Nat × Nat) : ¬ JointInstance σ zeroFailed p := by
  obtain ⟨u, v⟩ := p
  rw [zeroFailed, joint_instance]
  rintro ⟨_, h⟩
  cases h

/-- **E3.** The pair's probe fails, after its left field gave `zero` (B2). -/
theorem e3_probe (D : DecisionMap) :
    N.L.probe D .zero = .value .zero ∧ Prod.L.probe D zeroFailed = .fail :=
  ⟨rfl, rfl⟩

/-- A consumer that selects the first field of a constructor (the generated selector reads the
field and never the other). -/
def first : Prod.L N.L N.L → N.L
  | .mk a _ => a
  | _ => .fail

/-- **E3.** The consumer that selects the left field still gets `zero`, from the probe and
under every valuation: the failure of the right field is undemanded (TRACE "P4", D20). -/
theorem e3_first (D : DecisionMap) (σ : Valuation) :
    N.L.probe D (first zeroFailed) = .value .zero ∧ N.L.sem σ (first zeroFailed) = .value 0 :=
  ⟨rfl, rfl⟩

/-! ## P4.2, B4 and B5 -/

/-- `x` (path `[0]`) a number, `y` (path `[1]`) a number, `p` (path `[2]`) a pair of numbers. -/
def Γ4 : TypingCtx := fun q =>
  if q = [0] ∨ q = [1] then some (.data .nat)
  else if q = [2] then some (.data (.prod .nat .nat)) else none

def x : ID := .prog [0]
def y : ID := .prog [1]
def p : ID := .prog [2]

/-- Two number holes. -/
def xy : Prod.L N.L N.L := .mk (.hole x) (.hole y)

theorem xy_typed : Prod.L.TY Γ4 xy := .mk (N.L.Typed.hole rfl) (N.L.Typed.hole rfl)

/-- **B4** at number fields, under the empty map. -/
theorem b4_xy : ∃ u v, Instance (smodel Γ4 []) (N.L.hole x) u ∧
    Instance (smodel Γ4 []) (N.L.hole y) v :=
  common_model_mk DecisionMap.wellScoped_nil (Compatible.nil _) xy_typed rfl

/-- **B4** under a compatible map that decides `x` to `succ`: the value is `(succ x', y)`. -/
def Dx : DecisionMap := [(x, .ctor 1 1)]

theorem Dx_ok : Dx.WellScoped ∧ Compatible Γ4 Dx :=
  ⟨DecisionMap.wellScoped_sound (by decide), compatibleB_sound (by decide)⟩

theorem b4_Dx_probe :
    Prod.L.probe Dx xy = .value (.mk (.succ (.hole (.arg 0 x))) (.hole y)) := rfl

/-- The value of `xy` under `Dx`. -/
def xyDx : Prod.L N.L N.L := .mk (.succ (.hole (.arg 0 x))) (.hole y)

theorem b4_Dx : JointInstance (smodel Γ4 Dx) xyDx (1, 0) ∧ ∃ q, JointInstance (smodel Γ4 Dx) xyDx q :=
  ⟨by unfold JointInstance; decide +kernel, (common_model Dx_ok.1 Dx_ok.2 xy_typed b4_Dx_probe).2.2.2⟩

/-- **B5, sharing.** One number hole in both fields. -/
def xx : Prod.L N.L N.L := .mk (.hole x) (.hole x)

theorem xx_typed : Prod.L.TY Γ4 xx := .mk (N.L.Typed.hole rfl) (N.L.Typed.hole rfl)

/-- **B5.** Every joint instance of `xx` is on the diagonal, under every valuation. -/
theorem b5_diagonal (σ : Valuation) (u v : Nat) : JointInstance σ xx (u, v) → u = v := by
  rw [xx, joint_instance]
  rintro ⟨hu, hv⟩
  have := hu.symm.trans hv
  cases this
  rfl

/-- **B5.** And the common model gives one: `(0, 0)`. -/
theorem b5_shared : JointInstance (smodel Γ4 []) xx (0, 0) ∧
    ∃ q, JointInstance (smodel Γ4 []) xx q :=
  ⟨by unfold JointInstance; decide +kernel,
    (common_model DecisionMap.wellScoped_nil (Compatible.nil _) xx_typed rfl).2.2.2⟩

/-- **B5, a shaped default.** A field that is itself a fresh pair hole. -/
def xp : Prod.L N.L (Prod.L N.L N.L) := .mk (.hole x) (.hole p)

theorem xp_probe : Prod.L.probe [] xp = .value xp := rfl

/-- **B5.** The common model gives the pair hole the witness of its type code, `(0, 0)`, so
both fields have an instance under the one valuation. The nested pair has no `Semantics`
instance (F8): its meaning is stated field by field, as in B1. -/
theorem b5_shaped :
    N.L.sem (smodel Γ4 []) (.hole x) = .value 0 ∧
    sem (smodel Γ4 []) (Prod.L.hole p : Prod.L N.L N.L) = .value (0, 0) ∧
    WellTypedValuation Γ4 (smodel Γ4 []) :=
  ⟨by decide +kernel, by decide +kernel,
    (smodel_spec DecisionMap.wellScoped_nil (Compatible.nil Γ4)).2.2⟩

/-- **Q3.** The untyped model gives the fresh pair hole the nullary default `app 0 []`, which
is no pair. -/
theorem b5_untyped_fails :
    sem (DecisionMap.model []) (Prod.L.hole p : Prod.L N.L N.L) = .fail := by decide +kernel

/-! ## P4.2, E1: the hazard against the premise P4.3 recommends -/

/-- A context typing the root `i` as a number. -/
def Γnum : TypingCtx := fun q => if q = [0] then some (.data .nat) else none

/-- A context typing the root `i` as a pair of numbers. -/
def Γpair : TypingCtx := fun q => if q = [0] then some (.data (.prod .nat .nat)) else none

/-- `raw` is typed when both its fields are, by the owner's table. -/
def RawTyped (Γ : TypingCtx) : Prop :=
  N.L.Typed Γ (.hole i) ∧ Prod.L.TY Γ (Prod.L.hole i : Prod.L N.L N.L)

/-- **E1.** Under no context are both fields of `raw` typed: the root would need two type codes. -/
theorem e1_untyped (Γ : TypingCtx) : ¬ RawTyped Γ := by
  rintro ⟨h₁, h₂⟩
  cases h₁ with
  | hole h₁ =>
    cases h₂ with
    | hole h₂ =>
      rw [h₁] at h₂
      cases h₂

/-- **E1**, the root a number: the pair field is not typed. -/
theorem e1_num : N.L.Typed Γnum (.hole i) ∧ ¬ Prod.L.TY Γnum (Prod.L.hole i : Prod.L N.L N.L) :=
  ⟨.hole rfl, fun h => e1_untyped Γnum ⟨.hole rfl, h⟩⟩

/-- **E1**, the root a pair: the number field is not typed. -/
theorem e1_pair : Prod.L.TY Γpair (Prod.L.hole i : Prod.L N.L N.L) ∧ ¬ N.L.Typed Γpair (.hole i) :=
  ⟨.hole rfl, fun h => e1_untyped Γpair ⟨h, .hole rfl⟩⟩

/-- **E1, through an alias.** A typed term at two roots, `x` a number and `p` a pair, and a
well-scoped map that aliases `x` to `p`: its probe gives the hazard, a number hole and a pair
hole at one root. Every goodness accepts the term (both holes are roots); only compatibility
rejects the map. This is why a stronger goodness can't replace the typed premise. -/
def xpAlias : DecisionMap := [(x, .alias p)]

theorem e1_alias_ws : xpAlias.WellScoped := DecisionMap.wellScoped_sound (by decide)

theorem e1_alias_probe : Prod.L.probe xpAlias xp = .value (.mk (.hole p) (.hole p)) := rfl

theorem e1_alias_typed : N.L.Typed Γ4 (.hole x) ∧ Prod.L.TY Γ4 (Prod.L.hole p : Prod.L N.L N.L) :=
  ⟨.hole rfl, .hole rfl⟩

theorem e1_alias_incompatible : ¬ Compatible Γ4 xpAlias := fun h =>
  absurd ((compatibleB_iff _ _).mpr h) (by decide)

/-- The value has no joint instance under any valuation. -/
theorem e1_alias_no_joint (σ : Valuation) (u : Nat) (w : Nat × Nat) :
    ¬ (N.L.sem σ (.hole p) = .value u ∧ sem σ (Prod.L.hole p : Prod.L N.L N.L) = .value w) := by
  rintro ⟨hu, hw⟩
  apply no_common (σ p)
  constructor
  · have hu' : Sem.ofOption (N.L.decode (σ p)) = .value u := hu
    cases h : N.L.decode (σ p) <;> rw [h] at hu' <;> simp_all [Sem.ofOption]
  · have hw' : Sem.ofOption (decodePair N.L N.L (σ p)) = .value w := hw
    cases h : decodePair N.L N.L (σ p) <;> rw [h] at hw' <;> simp_all [Sem.ofOption]

/-! ## P4.2, E2: a binary constructor for a number hole -/

/-- The map deciding the number root `x` with the pair constructor. -/
def Dbin : DecisionMap := [(x, .ctor 0 2)]

/-- A valuation giving `x` a pair. -/
def σbin : Valuation := Valuation.ofRoots fun q => if q = [0] then .app 0 [.app 0 [], .app 0 []] else .app 0 []

/-- **E2.** The map is well-scoped and `σbin` satisfies it, coherently; but under it the number
hole has no value, and the map is not compatible with `Γ4`: B4's premise fails at
`Compatible`. The probe agrees: the number field fails. -/
theorem e2 :
    Dbin.WellScoped ∧ Coherent σbin ∧ (σbin ⊨ Dbin) ∧ N.L.sem σbin (.hole x) = .fail ∧
    ¬ Compatible Γ4 Dbin ∧ Prod.L.probe Dbin xy = .fail :=
  ⟨DecisionMap.wellScoped_sound (by decide), Valuation.ofRoots_coherent _,
    fun e he => by simp only [Dbin, List.mem_singleton] at he; subst he; decide +kernel,
    by decide +kernel, fun h => absurd ((compatibleB_iff _ _).mpr h) (by decide), rfl⟩

/-! ## E4: P3's I6 and I7, unchanged -/

example : (∃ σ, Coherent σ ∧ Instance σ (guardedAt 1 0 .false) Bool.false) ∧
    (∃ σ, Coherent σ ∧ Instance σ (guardedAt 2 1 .true) Bool.true) := apart_fields
example (σ : Valuation) (q : Bool × Bool) : ¬ JointInstance σ apart q := apart_no_pair σ q
example (σ : Valuation) (q : Bool × Bool) :
    JointInstance σ together q ↔ (σ xB).ctorIs 0 0 = true ∧ q = (Bool.false, Bool.false) :=
  together_joint σ q

end Cleap.Tests.ProdP4

/-! ## Axiom pins -/

/-- info: 'Cleap.Tests.ProdP4.no_common' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Tests.ProdP4.no_common
/-- info: 'Cleap.Tests.ProdP4.raw_no_joint' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Tests.ProdP4.raw_no_joint
/-- info: 'Cleap.Tests.ProdP4.apart_never_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Tests.ProdP4.apart_never_value
/-- info: 'Cleap.Tests.ProdP4.b3_N' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Tests.ProdP4.b3_N
/-- info: 'Cleap.Tests.ProdP4.e3_no_instance' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Tests.ProdP4.e3_no_instance
/-- info: 'Cleap.Tests.ProdP4.b5_shared' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Tests.ProdP4.b5_shared
/-- info: 'Cleap.Tests.ProdP4.b5_shaped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Tests.ProdP4.b5_shaped
/-- info: 'Cleap.Tests.ProdP4.e1_untyped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Tests.ProdP4.e1_untyped
/-- info: 'Cleap.Tests.ProdP4.e2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Tests.ProdP4.e2
