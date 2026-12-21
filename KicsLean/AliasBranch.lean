import KicsLean.StoreBuilt
theorem CleapLibraryModule.KicsLean.AliasBranch.runtime : True := trivial

/-!
# KicsLean.AliasBranch: posting through an alias, the laws (steps S6 and S7)

doc/TASK-S6.md X1–X7, R1–R5; doc/TASK-S7.md X1–X5; doc/DESIGN.md Q27, D36, D37, D41.

Step S6 prototyped, beside the present definitions, a branch and an exact store that read
references through canonical representatives. Step S7 made them the search's own: admission
(`LinAtom.refsOK`) checks reachability (G9's `Reach`), `Branch.Valid` asks for it, the store of a
branch is the exact store of its **canonized** log (`Branch.clog`), and the leaf check (`leafLabel`)
reads it, expanding the solver's model to the raw columns (`AtomLog.expand`). The generic reading
laws live in `KicsLean.Canonize`, below the branch. This module keeps the laws of step S6 that are
about the branch, restated over the search's definitions:

* **S6.1, representatives (X1, R1).** `canon_ends`: on a well-scoped map the representative is found
  within `D.length + 1` steps and is never an aliased key (the invariant is `WellScoped.acyclic`;
  the search keeps every map well-scoped). `canon_typeCode`: it keeps the type code.
  `canon_value` (in `KicsLean.Canonize`): it keeps the value of a **reachable** ID, and
  `canon_value_dead` shows that the premise is needed.
* **S6.2, admission (X2, R2).** `refsOK_reads`: under every valuation that holds for a valid
  branch, each reference of an admitted atom is defined, has its representative's value and decodes
  as a number. Agreement on maps without aliases (X5) is `LinAtom.refsOK_eq_scoped`,
  `Branch.valid_iff_scoped` and `Branch.clog_noAlias`.
* **S6.3, the store (X3, X4, R4, R5).** `exactStoreA S D A` is the exact store of the canonized
  log's columns; the leaf check builds `exactStoreA S b.map b.log` (by definition). R4:
  `exactStoreA_of_valid`, `exactStoreA_sound`, `exactStoreA_complete` and `exactStoreA_law`. R5:
  `allTrue_canonize_stable` and `Branch.Valid.stable`. Certificate replay: a branch the leaf check
  drops has no valuation that holds for it (`leafLabel_none`).
-/

namespace KicsLean

open DecisionMap Linear

/-! ## S6.1: representatives (X1, R1) -/

section Canon

variable {D : DecisionMap}

/-- **R1, it ends.** On a well-scoped map the bounded walk is stable from fuel `D.length + 1` on,
and its result is never an aliased key. The invariant is `WellScoped.acyclic`. -/
theorem canon_ends (hD : D.WellScoped) (i : ID) :
    (∀ f, D.length + 1 ≤ f → D.canonF f i = D.canon i) ∧ ∀ j, D.lookup (D.canon i) ≠ some (.alias j) :=
  ⟨fun f hf => (canonF_stable hD f i hf).trans (canon_eq i).symm, lookup_canon_ne_alias hD i⟩

/-- **R1, it keeps the type code.** -/
theorem canon_typeCode {S : TypingCtx} (hC : Compatible S D) (i : ID) :
    typeCodeOf S (D.canon i) = typeCodeOf S i :=
  typeCodeOf_canon hC i

/-- **R1, the premise is needed.** For a dead field the value law fails: with `y` aliased to `x` and
`x` decided to zero, the representative of `y.0` is `x.0`, and a coherent valuation satisfying the map
may give the two (phantom) fields different values. -/
theorem canon_value_dead : ∃ (D : DecisionMap) (σ : Valuation) (i : ID),
    D.WellScoped ∧ Coherent σ ∧ (σ ⊨ D) ∧ σ (D.canon i) ≠ σ i := by
  let x : ID := .prog [0]
  let y : ID := .prog [1]
  let D : DecisionMap := [(y, .alias x), (x, .ctor 0 0)]
  let σ : Valuation := fun i => if i = .arg 0 y then .app 1 [] else .app 0 []
  refine ⟨D, σ, .arg 0 y, wellScoped_sound (by decide), ?_, ?_, ?_⟩
  · intro i t h
    by_cases hi : i = .arg 0 y <;> simp [σ, hi, GTerm.arity] at h
  · intro e he
    simp only [D, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> decide
  · have hc : D.canon (.arg 0 y) = .arg 0 x := by decide
    rw [hc]
    simp [σ, x, y]

end Canon

/-! ## S6.2: admission through representatives (X2, R2) -/

/-- **R2.** Under every valuation that holds for a valid branch, each reference of an admitted atom
is a node of the valuation's tree (`Defined`), has the value of its representative, and decodes as a
number. -/
theorem refsOK_reads {S : TypingCtx} {b : Branch} (hV : b.Valid S) {σ : Valuation}
    (hH : b.Holds S σ) {a : LinAtom} (hr : a.refsOK S b.map = true) :
    ∀ x ∈ a.refs, Defined σ x ∧ σ (b.map.canon x) = σ x ∧ ∃ n, N.L.decode (σ x) = some n := by
  intro x hx
  obtain ⟨hre, hty⟩ := LinAtom.refsOK_spec hr x hx
  obtain ⟨hd, he⟩ := canon_value hV.ws hH.coherent hH.sat hre
  exact ⟨hd, he, N.L.decode_of_matchesTypeCode (hH.wellTyped x .nat hty)⟩

/-- R2 for the logged atoms of a branch. -/
theorem Branch.Valid.reads {S : TypingCtx} {b : Branch} (hV : b.Valid S) {σ : Valuation}
    (hH : b.Holds S σ) : ∀ e ∈ b.log, ∀ x ∈ e.2.refs,
      Defined σ x ∧ σ (b.map.canon x) = σ x ∧ ∃ n, N.L.decode (σ x) = some n :=
  fun e he => refsOK_reads hV hH (LinAtom.refsOK_of (hV.refs e he))

/-! ## S6.3: the store through representatives (X3, X4, R4, R5) -/

/-- **The store through representatives (X4)**: the exact store of the canonized log's columns. The
leaf check builds `exactStoreA S b.map b.log`, which is `exactStore S b.map b.clog.cols`. -/
def exactStoreA (S : TypingCtx) (D : DecisionMap) (A : AtomLog) : Option ExactStore :=
  exactStore S D (A.canonize D).cols

section Store

variable {S : TypingCtx}

/-- **R4, existence.** For every valid branch the store through representatives is built. -/
theorem exactStoreA_of_valid {b : Branch} (hV : b.Valid S) :
    ∃ E, exactStoreA S b.map b.log = some E :=
  exactStore_of_valid hV

/-- **R4, soundness.** A valuation that holds for a valid branch reads, on the store's (canonical)
columns, a model of the store and of the canonized log's atoms. -/
theorem exactStoreA_sound {b : Branch} (hV : b.Valid S) {σ : Valuation} (hH : b.Holds S σ)
    {E : ExactStore} (hE : exactStoreA S b.map b.log = some E) :
    Linear.Models (envAt σ E.cols) (E.atoms ++ b.clog.toAtoms) :=
  hH.storeModel hV hE

/-- **R4, completeness.** A model of the store and of the canonized log's atoms gives one coherent
valuation that satisfies the map, makes the **raw** log true, and reads each canonical column as the
model does. -/
theorem exactStoreA_complete {b : Branch} (hV : b.Valid S) {E : ExactStore}
    (hE : exactStoreA S b.map b.log = some E) {ρ : Nat → Int}
    (hm : Linear.Models ρ (E.atoms ++ b.clog.toAtoms)) :
    ∃ σ, Coherent σ ∧ (σ ⊨ b.map) ∧ b.log.AllTrue σ ∧ NatAt σ b.clog.cols ∧
      ∀ k, k < b.clog.cols.length → envAt σ b.clog.cols k = ρ k := by
  obtain ⟨hmE, hmA⟩ := models_append.mp hm
  obtain ⟨σ, hσ, hsD, hN, henv⟩ := exactStore_complete hV.ws hE hmE
  have hA : b.clog.AllTrue σ :=
    AtomLog.true_iff.mpr ⟨hN, (models_congr (AtomLog.atomsWithin _) henv).mpr hmA⟩
  exact ⟨σ, hσ, hsD, (hV.allTrue_clog hσ hsD).mp hA, hN, henv⟩

/-- **Z2 through completeness.** The valuation `exactStoreA_complete` gives reads, on the raw
columns, the expansion of a model `m` of the store (`AtomLog.expand`). -/
theorem exactStoreA_expand {b : Branch} (hV : b.Valid S) {E : ExactStore}
    (hE : exactStoreA S b.map b.log = some E) {m : List Int}
    (hm : Linear.Models (envOf m) (E.atoms ++ b.clog.toAtoms)) :
    ∃ σ, Coherent σ ∧ (σ ⊨ b.map) ∧ b.log.AllTrue σ ∧ NatAt σ b.log.cols ∧
      ∀ k, k < b.log.cols.length → envAt σ b.log.cols k = envOf (b.log.expand b.map m) k := by
  obtain ⟨σ, hσ, hsD, hA, hN, henv⟩ := exactStoreA_complete hV hE hm
  exact ⟨σ, hσ, hsD, hA,
    AtomLog.expand_cert hV.ws (fun e he x hx => (hV.refs e he x hx).1) hσ hsD hN henv⟩

/-- **R4, the law.** The store through representatives and the canonized atoms have a model exactly
when one coherent valuation satisfies the map and makes the raw log true. -/
theorem exactStoreA_law {b : Branch} (hV : b.Valid S) {E : ExactStore}
    (hE : exactStoreA S b.map b.log = some E) :
    (∃ ρ, Linear.Models ρ (E.atoms ++ b.clog.toAtoms)) ↔
      ∃ σ, Coherent σ ∧ (σ ⊨ b.map) ∧ b.log.AllTrue σ := by
  constructor
  · rintro ⟨ρ, hm⟩
    obtain ⟨σ, hσ, hs, hA, -⟩ := exactStoreA_complete hV hE hm
    exact ⟨σ, hσ, hs, hA⟩
  · rintro ⟨σ, hσ, hs, hA⟩
    exact ⟨_, holds_store_model hE hσ hs ((hV.allTrue_clog hσ hs).mpr hA)⟩

/-! ### R5: stability -/

/-- **R5, stability (X4).** For posts admitted at a map `D`, and any later well-scoped extension
`D'` (a later alias may change representatives): under every coherent valuation that satisfies `D'`,
the raw log, its reading through the representatives of `D` and its reading through those of `D'`
are true together. So the set of assignments the log denotes does not depend on when the store is
built. -/
theorem allTrue_canonize_stable {D D' : DecisionMap} (hD : D.WellScoped) (hD' : D'.WellScoped)
    (hsub : ∀ e ∈ D, e ∈ D') {A : AtomLog} (hR : ∀ e ∈ A, ∀ x ∈ e.2.refs, D.Reach [] x)
    {σ : Valuation} (hc : Coherent σ) (hs : σ ⊨ D') :
    ((A.canonize D).AllTrue σ ↔ A.AllTrue σ) ∧ ((A.canonize D').AllTrue σ ↔ A.AllTrue σ) := by
  have hsD : σ ⊨ D := fun e he => hs e (hsub e he)
  exact ⟨allTrue_canonize_iff hD hR hc hsD,
    allTrue_canonize_iff hD' (fun e he x hx => Reach.extends hD hD' hsub (hR e he x hx)) hc hs⟩

/-- **R5 for the branch.** A post admitted on a branch stays admitted, with the same raw log, when a
well-scoped compatible extension of the map is reached; the denotation of the branch at the later map
is the denotation at the earlier one restricted to the later map. -/
theorem Branch.Valid.stable {b : Branch} (hV : b.Valid S) {D' : DecisionMap}
    (hws : D'.WellScoped) (hC : Compatible S D') (hsub : ∀ e ∈ b.map, e ∈ D') {σ : Valuation} :
    Branch.Valid S ⟨D', b.log⟩ ∧ (Branch.Holds S σ ⟨D', b.log⟩ → Branch.Holds S σ b) :=
  ⟨hV.extend hws hC hsub, fun h => ⟨h.coherent, h.wellTyped, fun e he => h.sat e (hsub e he), h.atoms⟩⟩

/-! ### Certificate replay -/

/-- **Certificate replay (X4).** A valid branch the leaf check drops has no valuation that holds for
it: the closing certificate is checked on the canonized store, and the raw log is true exactly when
the canonized one is. -/
theorem leafLabel_none {solver : List Atom → Verdict} {credit : Nat} {b : Branch}
    (hV : b.Valid S) (h : leafLabel S solver credit b = none) {σ : Valuation} :
    ¬ b.Holds S σ := by
  intro hH
  obtain ⟨l, hl⟩ := leafLabel_some (S := S) (solver := solver) (credit := credit) hV hH.coherent
    hH.sat hH.atoms
  rw [hl] at h
  cases h

end Store

/-- **X5 for the store.** Without aliases the store through representatives is the store of the raw
columns. -/
theorem exactStoreA_noAlias {S : TypingCtx} {D : DecisionMap} (h : D.hasAlias = false) (A : AtomLog) :
    exactStoreA S D A = exactStore S D A.cols := by
  simp [exactStoreA, AtomLog.canonize_noAlias h]

/-! ## Axioms (pinned) -/

/-- info: 'KicsLean.exactStoreA_law' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms exactStoreA_law
/-- info: 'KicsLean.LinAtom.refsOK' does not depend on any axioms -/
#guard_msgs in #print axioms LinAtom.refsOK
/-- info: 'KicsLean.canon_ends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms canon_ends
/-- info: 'KicsLean.canon_value_dead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms canon_value_dead
/-- info: 'KicsLean.refsOK_reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms refsOK_reads
/-- info: 'KicsLean.Branch.valid_iff_scoped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Branch.valid_iff_scoped
/-- info: 'KicsLean.allTrue_canonize_stable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms allTrue_canonize_stable
/-- info: 'KicsLean.leafLabel_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms leafLabel_none
/-- info: 'KicsLean.exactStoreA_expand' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms exactStoreA_expand

end KicsLean
