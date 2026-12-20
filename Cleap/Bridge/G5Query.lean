import Cleap.Bridge.GraphGenPair
-- These tests pin the long reports (step U1.3: the short mode is the default).
set_option cleap.messages.long true

/-!
# Cleap.Bridge.G5Query: a private witness beside a public input, the number example (step G5)

doc/TASK-G5.md; Fable's ruling on G5. The example throughout: a public number `x`, a private free
`y`, the result `y` under `x ≤ y` (`le`). Its graph at input `x` holds for every `v ≥ x`.

* **G5.0.** What happens today. The number route already accepts the example and generates both
  halves (`le.soundAt`, `le.coversAt`): its completeness relation `CmpF` picks the witness's root
  assignment **after** the answer, agreeing with the input on the roots the environment read (here
  the public root) and well-typed (the domain). The pair route refuses three shapes, pinned in
  `Cleap/Bridge/G5Pair.lean`.
* **B2 (G5.3).** Soundness and coverage over decoded values at each `x`: the generated `le.soundAt`
  and `le.coversAt`, read at `x = 2`.
* **T1.** At `x = 2` the outputs 2 and 3 are covered, by different valuations; no valuation at all
  represents both (`rep_unique`: a represented value is the meaning of the hole on `y`'s root).
* **T2.** Coverage with the witness chosen before the answer is refuted at `x = 2`
  (`not_witnessFirst`).
* **E3 on the example (G5.2).** `le_ext`: `env_ext` with the extension of `realises_priv` (the
  source's `y` put on root `[1]`, `PubExt`), over the public environment of `x` on root `[0]`.
* **T3.** The mutant rule whose extension may change the public root (`extAny`): from the input 2 it
  "completes" the output 1 (`t3_mutant_covers`), which is not in the graph at 2 (`t3_not_graph`);
  the real premise `PubExt` refuses that extension (`t3_refused`).
-/

open Cleap.Tests (N)
open Cleap.Std.N
open KicsLean (Valuation Supply)
open KicsLean.NegProjection (Interface Public)
open Cleap.Source (Val Total Derives Le Env Tm)
open Cleap.Bridge.Graph (selGraph CandRep LateRep Dom iface numGraph CanonOn PubExt overPriv EnvReads)
open Cleap.Bridge.PairEnvKit (Real HoleScalar extE)
open Cleap.Bridge.PairEnvJoint (CompletesUpTo RealisesUpTo Keeps env_ext)
open Cleap.Bridge.PairFrame (OK)
open Cleap.Bridge (scalarView defaultSchedule Faithful)

namespace Cleap.Bridge.G5Query

/-! ## G5.0, G5.3: the example on the number route, generated -/

/-- **The example**: `y` where `x ≤ y`; `x` public, `y` private. -/
@[logic] def le : N := let x : N := free; let y : N := free; atom!(x ≤ y) &> y

/--
info: #logic_graph Cleap.Bridge.G5Query.le: 1 public binder(s), in source order (the order of the public environment):
  x: leading unknown 0, root [0]
private leading unknowns: [y (1)]
names: read off the binders of `LogicSkel.Cleap.Bridge.G5Query.le`, as the elaborator recorded them; positions and roots are checked by the kernel (`Cleap.Bridge.G5Query.le.opened`, `Cleap.Bridge.G5Query.le.pubsTyped`)
le.graph_iff: at the input x, the number v is in the graph exactly when x ≤ v (on numbers: the private unknown is the result, removed by the one-point rule)
added: [Cleap.Bridge.G5Query.le.pubs,
 Cleap.Bridge.G5Query.le.sel,
 Cleap.Bridge.G5Query.le.body,
 Cleap.Bridge.G5Query.le.opened,
 Cleap.Bridge.G5Query.le.graph,
 Cleap.Bridge.G5Query.le.pubsTyped,
 Cleap.Bridge.G5Query.le.pubsNodup,
 Cleap.Bridge.G5Query.le.pub,
 Cleap.Bridge.G5Query.le.pubTyped,
 Cleap.Bridge.G5Query.le.graph_iff]
-/
#guard_msgs in
#logic_graph le public x
/--
info: #logic_graph_sound Cleap.Bridge.G5Query.le: public roots [[0]]
Cleap.Bridge.G5Query.le.sndAt: 7 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×1, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.atom ×1, Cleap.Bridge.PairSound.OpsRel.cons ×2, Cleap.Bridge.PairSound.OpsRel.nil ×1, Cleap.Bridge.PairSound.Snd.var ×1
Cleap.Bridge.G5Query.le.snd: derived from Cleap.Bridge.G5Query.le.sndAt by the `let` rule (snd_of_openN)
added: [Cleap.Bridge.G5Query.le.sndAt,
 Cleap.Bridge.G5Query.le.graphSound,
 Cleap.Bridge.G5Query.le.soundAt,
 Cleap.Bridge.G5Query.le.snd,
 Cleap.Bridge.G5Query.le.soundAtRead]
-/
#guard_msgs in
#logic_graph_sound le
/--
info: #logic_graph_covers Cleap.Bridge.G5Query.le at Cleap.Bridge.defaultSchedule: public roots [[0]]
route: resource growth and the solver's progress along a leaf
Cleap.Bridge.G5Query.le.cmpAt: 7 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×2, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.PairRoute.CmpF.atom ×1, Cleap.Bridge.PairComplete.Cmp.var ×1
Cleap.Bridge.G5Query.le.cmpF: derived from Cleap.Bridge.G5Query.le.cmpAt by the `let` rule (cmpF_of_openN; each public value completed at its own root)
added: [Cleap.Bridge.G5Query.le.cmpAt,
 Cleap.Bridge.G5Query.le.cmpF,
 Cleap.Bridge.G5Query.le.graphCovers,
 Cleap.Bridge.G5Query.le.coversAt,
 Cleap.Bridge.G5Query.le.coversAtRead]
-/
#guard_msgs in
#logic_graph_covers le

/-! ## B2 (G5.3): the user's statements at `x = 2` -/

theorem graph_2 : numGraph le.body 2 (Val.ofNat 2) :=
  ⟨Total.ofNat 2, Derives.let_ (u := Val.ofNat 2) Derives.free
    (.guard (.atom rfl rfl) (Derives.var (Le.refl _)))⟩

theorem graph_3 : numGraph le.body 2 (Val.ofNat 3) :=
  ⟨Total.ofNat 3, Derives.let_ (u := Val.ofNat 3) Derives.free
    (.guard (.atom rfl rfl) (Derives.var (Le.refl _)))⟩

/-- At `x = 2` the output 1 is not in the graph: `2 ≤ 1` fails. -/
theorem not_graph_1 : ¬ numGraph le.body 2 (Val.ofNat 1) := by
  rintro ⟨hv, hd⟩
  obtain ⟨w, -, hw⟩ := Derives.let_iff.mp hd
  rcases Derives.guard_iff.mp hw with h | ⟨ha, hr⟩
  · exact hv.ne_bot h
  · have hw1 : w = Val.ofNat 1 := ((Total.ofNat 1).le_eq (Derives.var_iff.mp hr)).symm
    subst hw1
    rcases Derives.atom_iff.mp ha with h | ⟨-, s, hs, ht⟩
    · cases h
    · rw [show Cleap.Source.linVal _ _ = some 1 from rfl] at hs
      cases hs
      exact absurd ht (by decide)

/-- **B2, soundness at `x = 2`** (generated): a value represented where the public root holds 2 is
in the graph at 2. -/
example : ∀ (σ : Valuation) (v : Val .nat), PVal.gval (σ (.prog le.pub)) = Val.ofNat 2 →
    CandRep le.ctx le.L scalarView σ v → numGraph le.body 2 v :=
  le.soundAt 2

/-! ## T1, T2: the witness depends on the answer -/

/-- What the program means at a valuation: the meaning of the hole on `y`'s root, when the guard
holds. -/
theorem le_val (σ : Valuation) (n : Nat) (w : N)
    (h : KicsLean.BranchTerm.semA σ (le.L n Supply.root) = .value w) :
    ∃ b, KicsLean.N.L.semA σ
        (KicsLean.NonDet.hole (Cleap.Supply.idAt 1 Supply.root) : Cleap.Std.N.L).toRef = .value b ∧
      w = Cleap.Std.N.L.ofVal b := by
  obtain ⟨b, hb, rfl⟩ := Cleap.Bridge.PairRoute.value_toRef h
  refine ⟨b, ?_, rfl⟩
  simp only [le.L, _root_.Bool.L.toRef_ofRef] at hb
  rw [Cleap.Bridge.PairGenRules.toRef_ensureL, KicsLean.ensureL_semA] at hb
  · split at hb <;> first | exact hb | cases hb
  · exact KicsLean.linAtom_holeFree _ _ _ _

/-- A represented value is the meaning of the hole on `y`'s root at that valuation. -/
theorem candRep_val {σ : Valuation} {v : Val .nat}
    (h : CandRep le.ctx le.L scalarView σ v) :
    ∃ b, KicsLean.N.L.semA σ
        (KicsLean.NonDet.hole (Cleap.Supply.idAt 1 Supply.root) : Cleap.Std.N.L).toRef = .value b ∧
      v = Val.ofNat b := by
  obtain ⟨_, _, _, c, w, hc, hH, hI, hv⟩ := h
  obtain ⟨b, hb, rfl⟩ := le_val σ _ w (KicsLean.searchP_sound _ (le.good _) (le.typed _) hc hH hI)
  refine ⟨b, hb, ?_⟩
  cases hv
  exact Cleap.Bridge.PairRoute.enc_ofVal b

/-- **One valuation represents at most one value.** -/
theorem rep_unique {σ : Valuation} {v₁ v₂ : Val .nat}
    (h₁ : CandRep le.ctx le.L scalarView σ v₁) (h₂ : CandRep le.ctx le.L scalarView σ v₂) :
    v₁ = v₂ := by
  obtain ⟨b₁, e₁, rfl⟩ := candRep_val h₁
  obtain ⟨b₂, e₂, rfl⟩ := candRep_val h₂
  rw [e₁] at e₂
  cases e₂
  rfl

/-- Late representation is representation by a candidate (round `J` of fee slice 0). -/
theorem candRep_of_lateRep {sch : KicsLean.ISchedule} {σ : Valuation} {v : Val .nat}
    (h : LateRep le.ctx sch le.L scalarView σ v) : CandRep le.ctx le.L scalarView σ v := by
  obtain ⟨J, hJ⟩ := (h 0).1
  obtain ⟨c, hc, -, hH, b, hI, hv⟩ := hJ J (Nat.le_refl _)
  exact ⟨0, sch, J, c, b, hc, hH, hI, hv⟩

/-- **T1.** At `x = 2` the output 2 is covered. -/
theorem t1_two : ∃ σ, Dom le.ctx (iface le.pub) σ ∧ σ (.prog le.pub) = Cleap.Tests.AtomSurface.gn 2 ∧
    LateRep le.ctx defaultSchedule le.L scalarView σ (Val.ofNat 2) :=
  le.coversAt 2 _ graph_2

/-- **T1.** At `x = 2` the output 3 is covered. -/
theorem t1_three : ∃ σ, Dom le.ctx (iface le.pub) σ ∧ σ (.prog le.pub) = Cleap.Tests.AtomSurface.gn 2 ∧
    LateRep le.ctx defaultSchedule le.L scalarView σ (Val.ofNat 3) :=
  le.coversAt 2 _ graph_3

/-- **T1.** No valuation represents both 2 and 3. -/
theorem t1_none (σ : Valuation) :
    ¬ (CandRep le.ctx le.L scalarView σ (Val.ofNat 2) ∧ CandRep le.ctx le.L scalarView σ (Val.ofNat 3)) :=
  fun ⟨h₂, h₃⟩ => absurd (rep_unique h₂ h₃) (by decide)

/-- **T1.** So the two coverings use different valuations. -/
theorem t1_different {σ₂ σ₃ : Valuation}
    (h₂ : LateRep le.ctx defaultSchedule le.L scalarView σ₂ (Val.ofNat 2))
    (h₃ : LateRep le.ctx defaultSchedule le.L scalarView σ₃ (Val.ofNat 3)) : σ₂ ≠ σ₃ := by
  rintro rfl
  exact t1_none σ₂ ⟨candRep_of_lateRep h₂, candRep_of_lateRep h₃⟩

/-- **The witness chosen before the answer** (T2's scratch statement): one valuation of the domain
at `x` represents every value of the graph at `x`. -/
def WitnessFirst (x : Nat) : Prop :=
  ∃ σ, Dom le.ctx (iface le.pub) σ ∧ σ (.prog le.pub) = Cleap.Tests.AtomSurface.gn x ∧
    ∀ v, numGraph le.body x v → LateRep le.ctx defaultSchedule le.L scalarView σ v

/-- **T2.** Refuted at `x = 2`: E1's order cannot be swapped. -/
theorem not_witnessFirst : ¬ WitnessFirst 2 := fun ⟨σ, _, _, h⟩ =>
  t1_none σ ⟨candRep_of_lateRep (h _ graph_2), candRep_of_lateRep (h _ graph_3)⟩

/-! ## E3 on the example (G5.2, B1 instantiated): the private unknown by extension -/

/-- The public environment: `x`, the hole on root `[0]`. -/
def pubN : Nat → Valuation → Env [.nat] :=
  fun _ => Real.env (Real.free (α := Cleap.Std.N.L) Real.nil [0])

theorem pubN_reads : EnvReads (iface [0]) pubN :=
  Cleap.Bridge.Graph.envReads_real _ (by decide)

/-- The example's guard and result, under `x` and `y`. -/
def ecN : Tm [.nat, .nat] .bit := .atom .le [(1, .there .here), (-1, .here)] 0
def eN : Tm [.nat, .nat] .nat := .var .here

example : le.body = .let_ .free (.guard ecN eN) := rfl

/-- The whole environment: `y` on root `[1]` over the public one. -/
abbrev envN (n : Nat) : Valuation → Env [.nat, .nat] := extE Cleap.Std.N.L [1] (pubN n)

/-- The readers, as source derivations in the whole environment (they keep the valuation). -/
def GN (n : Nat) (σ : Valuation) : Prop := Derives (envN n σ) ecN .one
def RN (n : Nat) (σ : Valuation) (w : N) : Prop := Derives (envN n σ) eN (Faithful.enc w)

theorem keepsN : Keeps le.ctx envN ecN eN GN RN :=
  Cleap.Bridge.PairEnvJoint.Keeps.of (fun _ _ _ d => d) (fun _ _ _ _ d => d)

/-- **E3 on the example**: from any valuation of the domain, every source answer under the public
part it reads is completed at an extension that keeps E2 (`PubExt`). -/
theorem le_ext : CompletesUpTo le.ctx (overPriv (iface [0]) pubN)
    (PubExt (iface [0]) (Dom le.ctx (iface [0])) pubN) ecN eN GN RN :=
  env_ext (Cleap.Bridge.Graph.realises_priv (α' := Cleap.Std.N.L) pubN_reads (by decide)
    (by decide) ecN eN) keepsN

/-! ## T3: an extension that may change the public root -/

/-- The number `m` as an answer. -/
abbrev nN (m : Nat) : N := Cleap.Std.N.L.ofVal m

/-- The input `x = 2`, canonical. -/
def σ₂ : Valuation := Valuation.ofRoots (Cleap.Bridge.PairEnvKit.upd (Cleap.Bridge.PairEnvKit.base le.ctx) [0]
  (HoleScalar.gr (α := Cleap.Std.N.L) (nN 2)))

/-- `x = 1`, `y = 1`. -/
def σ₁ : Valuation := Valuation.ofRoots (Cleap.Bridge.PairEnvKit.upd (Cleap.Bridge.PairEnvKit.upd
  (Cleap.Bridge.PairEnvKit.base le.ctx) [0] (HoleScalar.gr (α := Cleap.Std.N.L) (nN 1))) [1]
  (HoleScalar.gr (α := Cleap.Std.N.L) (nN 1)))

theorem envN_σ₁ (n : Nat) : envN n σ₁ = .cons (Val.ofNat 1) (.cons (Val.ofNat 1) .nil) := by
  show Env.cons (Cleap.Bridge.PairEnv.valOf σ₁ _) (Env.cons (Cleap.Bridge.PairEnv.valOf σ₁ _) .nil) = _
  rw [Cleap.Bridge.PairEnvKit.valOf_hole (α := Cleap.Std.N.L) (u := nN 1) rfl,
    Cleap.Bridge.PairEnvKit.valOf_hole (α := Cleap.Std.N.L) (u := nN 1) rfl,
    Cleap.Bridge.PairRoute.enc_ofVal]

theorem pubN_σ₂ (n : Nat) : pubN n σ₂ = .cons (Val.ofNat 2) .nil := by
  show Env.cons (Cleap.Bridge.PairEnv.valOf σ₂ _) .nil = _
  rw [Cleap.Bridge.PairEnvKit.valOf_hole (α := Cleap.Std.N.L) (u := nN 2) rfl,
    Cleap.Bridge.PairRoute.enc_ofVal]

/-- **T3, the mutant.** With `extAny` (the extension may change anything, the public root
included), the readers "complete" the output 1 from the input 2: at `σ₁`, where `x = y = 1`. -/
theorem t3_mutant_covers : ∃ n σ, Cleap.Bridge.PairEnv.extAny 0 σ₂ n σ ∧ OK le.ctx σ ∧ GN n σ ∧
    RN n σ (nN 1) := by
  refine ⟨0, σ₁, trivial, Cleap.Bridge.PairEnvKit.ok_ofRoots ?_, ?_, ?_⟩
  · exact Cleap.Bridge.PairEnvKit.rootsTyped_upd (Cleap.Bridge.PairEnvKit.rootsTyped_upd
      (Cleap.Bridge.PairEnvKit.rootsTyped_base _) (by decide) (HoleScalar.gr_matches _)) (by decide)
      (HoleScalar.gr_matches _)
  · show Derives (envN 0 σ₁) ecN .one
    rw [envN_σ₁]; exact .atom rfl rfl
  · show Derives (envN 0 σ₁) eN _
    rw [envN_σ₁, Cleap.Bridge.PairRoute.enc_ofVal]; exact Derives.var (Le.refl _)

/-- **T3, the claim is wrong**: 1 is not in the graph at 2. -/
theorem t3_not_graph : ¬ numGraph le.body 2 (Val.ofNat 1) := not_graph_1

/-- **T3, the real premise refuses the mutant's extension**: `σ₁` does not agree with `σ₂` on the
public root. -/
theorem t3_refused : ¬ PubExt (iface [0]) (Dom le.ctx (iface [0])) pubN 0 σ₂ 0 σ₁ := fun h => by
  have e := h.agree (.prog [0]) (List.mem_singleton_self _)
  exact absurd e (by decide)

/-- **T3, no extension keeping E2 completes 1 from 2**: whatever valuation the real rule reaches,
the readers there do not give 1. -/
theorem t3_real {n : Nat} {σ : Valuation}
    (hx : PubExt (iface [0]) (Dom le.ctx (iface [0])) pubN 0 σ₂ n σ) (hg : GN n σ)
    (hr : RN n σ (nN 1)) : False := by
  apply not_graph_1
  have hp : pubN n σ = pubN 0 σ₂ := (pubN_reads 0 n σ₂ σ hx.agree).symm
  have hd : Derives (pubN n σ) le.body (Val.ofNat 1) := by
    refine Derives.let_iff.mpr ⟨_, .free, Derives.guard_iff.mpr (.inr ⟨hg, ?_⟩)⟩
    have := hr; unfold RN at this; rwa [Cleap.Bridge.PairRoute.enc_ofVal] at this
  rw [hp, pubN_σ₂] at hd
  exact ⟨Total.ofNat 1, hd⟩

end Cleap.Bridge.G5Query

/-! ## Acceptance criterion 2: `env_at` keeps its statement, and is E3's identity instance -/

example : type_of% @Cleap.Bridge.PairEnvJoint.env_at =
    type_of% @Cleap.Bridge.PairEnvJoint.env_at_of_ext := rfl

/-! ## Axioms (acceptance criterion 1) -/

/--
info: 'Cleap.Bridge.G5Query.rep_unique' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.G5Query.rep_unique
/--
info: 'Cleap.Bridge.G5Query.t1_different' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.G5Query.t1_different
/--
info: 'Cleap.Bridge.G5Query.not_witnessFirst' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.G5Query.not_witnessFirst
/--
info: 'Cleap.Bridge.G5Query.le_ext' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.G5Query.le_ext
/--
info: 'Cleap.Bridge.G5Query.t3_mutant_covers' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Cleap.Bridge.G5Query.t3_mutant_covers
/--
info: 'Cleap.Bridge.G5Query.t3_refused' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Cleap.Bridge.G5Query.t3_refused
/--
info: 'Cleap.Bridge.G5Query.t3_real' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.G5Query.t3_real
