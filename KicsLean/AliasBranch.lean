import KicsLean.StoreBuilt

/-!
# KicsLean.AliasBranch: posting through an alias, the prototype (step S6, S6.1–S6.3)

doc/TASK-S6.md X1–X7, R1–R5; doc/DESIGN.md Q27, D36, D37, D41.

The present branch search admits an atom only when each reference is in the **raw** scope of the map
(`LinAtom.refsOK`, `DecisionMap.ScopedIn`): a field `arg t p` needs an entry `(p, ctor k a)` with
`t < a` at `p` itself. A field whose parent is aliased to an opened ID fails that test, though its
meaning is fine (REPORT-S4 F1). This module defines the alias-aware forms **beside** the present ones
(`refsOK`, `bchildren`, `Branch.Valid`, `exactStore` and `LegalS` are not changed) and proves their
laws.

**S6.1, representatives (X1, R1).** The representative is the existing `DecisionMap.canon`: it
follows alias decisions, and for a field it takes the field of its parent's representative
(`canon_arg`). Its three laws (`canon_ends`, `canon_typeCode`, `canon_value`):

* **it ends**: `canonF` is stable from fuel `D.length + 1` on, and the representative is never an
  aliased key. The invariant is the rank of `WellScoped.acyclic` (alias and argument edges decrease
  a rank); the search keeps every map well-scoped (`Completes.children_ws`), so the invariant holds
  on every branch it builds. The store proof of S4 did not need it; this proof does;
* **it keeps the type code**, for a map compatible with the typing context;
* **it keeps the value** under every coherent valuation that satisfies the map, for every
  **reachable** ID (G9's `Reach`). For a dead field the law is false (`canon_value_dead`): the value
  of a field below a zero is unconstrained, so "every ID" in X1 is read as "every reachable ID".

**S6.2, admission (X2, R2, R3).** X2's admissible field is exactly G9's reachability `D.Reach [] x`,
already used for bindings: a field `arg t p` is reachable when `p` is and the **representative** of
`p` carries a constructor decision with field `t` (`D.decision p`). Aliasing a parent to an opened
ID locates that decision; aliasing two unopened parents creates none. `LinAtom.refsOKA` checks it
with `reachB`, `bchildrenA` and `Branch.ValidA` are `bchildren` and `Branch.Valid` with it.
`bchildrenA_valid` (R3) is the preservation law, `refsOKA_reads` (R2) the reading law, and
`refsOKA_eq_refsOK`, `validA_iff_valid`, `bchildrenA_eq` the agreement on alias-free maps (X7).
A valid branch is always `ValidA` (`Branch.Valid.toA`).

**S6.3, the store (X3, X4, R4, R5).** The log keeps raw payloads (X3: key consistency, in
`bprobe`, compares raw payloads and is unchanged). The store reads a logged reference through its
representative **when it is built** (X4): `AtomLog.canonize D A` renames every reference by
`D.canon`, and `exactStoreA S D A` is the exact store of the canonized log's columns. Then:

* `Branch.ValidA.canonize`: an alias-aware valid branch, with its log canonized, is a valid branch in
  the present sense, so everything of S4 and S5 about the present store applies to it;
* R4: `exactStoreA_of_validA` (the store exists), `exactStoreA_sound` (a valuation that holds for the
  branch gives a model, its own environment on the canonical columns), `exactStoreA_complete` (a
  model gives a valuation that satisfies the map and the **raw** log and reads the columns as the
  model does), and `exactStoreA_law`;
* R5, stability: `canonize_extends` (canonizing at an earlier map, then at a later one, is
  canonizing at the later one), `allTrue_canonize` (under a valuation of a later map the raw log,
  its reading at the earlier map and its reading at the later one are true together), and
  `ValidA.extend` (admission is never lost). Duplicate elimination and column order are covered by
  the same statement: the law's right-hand side is about the raw log and does not mention columns.
  Certificate replay has its own statement: `leafLabelA` is the present leaf check on the canonized
  log, and a branch it drops has no valuation that holds for it (`leafLabelA_none`).

**The prototype search.** `bbfsA` is `bbfs` with `bchildrenA` and alias-aware refusals
(`refusalOfA`); it is used only by the test matrix (`KicsLean.AliasMatrix`). Its records agree with
the present ones on alias-free maps (`brecordA_eq`).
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

/-- **R1, it keeps the value** of a reachable ID, under every coherent valuation satisfying the map. -/
theorem canon_value (hD : D.WellScoped) {σ : Valuation} (hc : Coherent σ) (hs : σ ⊨ D) {i : ID}
    (hi : D.Reach [] i) : Defined σ i ∧ σ (D.canon i) = σ i :=
  ⟨Reach.defined hD hc hs hi, Reach.canon_eq hD hc hs hi⟩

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

/-- The representative of a reachable ID is in the raw scope. -/
theorem canon_scopedIn (hD : D.WellScoped) {i : ID} (hi : D.Reach [] i) : D.ScopedIn (D.canon i) :=
  Reach.scoped_canon hD rfl hi

/-- `reachB` is complete for the empty binding scope. -/
theorem reachB_complete (D : DecisionMap) : ∀ i, D.Reach [] i → D.reachB [] i = true
  | .prog _, _ => rfl
  | .arg t p, ⟨hp, h⟩ => by
    simp only [reachB, Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨reachB_complete D p hp, .inl ?_⟩
    rcases h with ⟨k, a, hd, ht⟩ | ⟨a, hm, _⟩
    · rw [hd]; exact decide_eq_true ht
    · simp at hm

/-- Without aliases every ID is its own representative. -/
theorem canon_noAlias (h : D.hasAlias = false) (i : ID) : D.canon i = i := by
  simp [canon, h]

/-- Without aliases, reachability is the raw scope. -/
theorem reach_iff_scopedIn (hD : D.WellScoped) (h : D.hasAlias = false) :
    ∀ i, D.Reach [] i ↔ D.ScopedIn i
  | .prog _ => Iff.rfl
  | .arg t p => by
    constructor
    · rintro ⟨hp, hk⟩
      refine ⟨(reach_iff_scopedIn hD h p).mp hp, ?_⟩
      rcases hk with ⟨k, a, hd, ht⟩ | ⟨a, hm, _⟩
      · simp only [decision, canon_noAlias h] at hd
        exact ⟨k, a, lookup_mem hd, ht⟩
      · simp at hm
    · intro hs; exact ScopedIn.reach hD hs

end Canon

/-! ## S6.2: admission through representatives (X2, R2, R3) -/

/-- **Alias-aware admission (X2).** Every reference is reachable (its parent's representative
carries a constructor decision with the field) and has the number type code. -/
def LinAtom.refsOKA (S : TypingCtx) (D : DecisionMap) (a : LinAtom) : Bool :=
  a.refs.all fun x => D.reachB [] x && typeCodeOf S x == some .nat

theorem LinAtom.refsOKA_spec {S : TypingCtx} {D : DecisionMap} {a : LinAtom}
    (h : a.refsOKA S D = true) : ∀ x ∈ a.refs, D.Reach [] x ∧ typeCodeOf S x = some .nat := by
  intro x hx
  have := List.all_eq_true.mp h x hx
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact ⟨reachB_sound D [] x this.1, this.2⟩

theorem LinAtom.refsOKA_of {S : TypingCtx} {D : DecisionMap} {a : LinAtom}
    (h : ∀ x ∈ a.refs, D.Reach [] x ∧ typeCodeOf S x = some .nat) : a.refsOKA S D = true := by
  apply List.all_eq_true.mpr
  intro x hx
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨reachB_complete D x (h x hx).1, (h x hx).2⟩

/-- **X7 for admission.** On a well-scoped map without aliases, alias-aware admission is the present
one. -/
theorem LinAtom.refsOKA_eq_refsOK {S : TypingCtx} {D : DecisionMap} (hD : D.WellScoped)
    (h : D.hasAlias = false) (a : LinAtom) : a.refsOKA S D = a.refsOK S D := by
  simp only [refsOKA, refsOK]
  congr 1
  funext x
  congr 1
  cases hr : D.reachB [] x <;> cases hs : D.scopedInB x <;> try rfl
  · exact absurd (reachB_complete D x ((reach_iff_scopedIn hD h x).mpr (scopedInB_sound D x hs)))
      (by simp [hr])
  · exact absurd (scopedInB_complete D x ((reach_iff_scopedIn hD h x).mp (reachB_sound D [] x hr)))
      (by simp [hs])

/-- Admission is weaker than the present check on every well-scoped map. -/
theorem LinAtom.refsOKA_of_refsOK {S : TypingCtx} {D : DecisionMap} (hD : D.WellScoped)
    {a : LinAtom} (h : a.refsOK S D = true) : a.refsOKA S D = true :=
  refsOKA_of fun x hx =>
    ⟨ScopedIn.reach hD (LinAtom.refsOK_spec h x hx).1, (LinAtom.refsOK_spec h x hx).2⟩

/-- **Alias-aware validity (R3).** `Branch.Valid` with references reachable rather than in raw scope. -/
structure Branch.ValidA (S : TypingCtx) (b : Branch) : Prop where
  ws : b.map.WellScoped
  compat : Compatible S b.map
  /-- Every reference is reachable and has the number type code. -/
  refs : ∀ e ∈ b.log, ∀ x ∈ e.2.refs, b.map.Reach [] x ∧ typeCodeOf S x = some .nat
  keys : (b.log.map Prod.fst).Nodup

namespace Branch

variable {S : TypingCtx}

theorem Valid.toA {b : Branch} (h : b.Valid S) : b.ValidA S :=
  ⟨h.ws, h.compat, fun e he x hx => ⟨ScopedIn.reach h.ws (h.refs e he x hx).1, (h.refs e he x hx).2⟩,
    h.keys⟩

theorem validA_root : Branch.root.ValidA S := (Branch.valid_root S).toA

/-- **X7 for validity.** Without aliases, alias-aware validity is the present one. -/
theorem validA_iff_valid {b : Branch} (h : b.map.hasAlias = false) : b.ValidA S ↔ b.Valid S := by
  constructor
  · intro hV
    exact ⟨hV.ws, hV.compat, fun e he x hx =>
      ⟨(reach_iff_scopedIn hV.ws h x).mp (hV.refs e he x hx).1, (hV.refs e he x hx).2⟩, hV.keys⟩
  · exact Valid.toA

/-- Posting a fresh key whose atom passes alias-aware admission keeps alias-aware validity. -/
theorem ValidA.post {b : Branch} (hb : b.ValidA S) {g : ID} {a : LinAtom}
    (hl : b.log.lookup g = none) (hr : a.refsOKA S b.map = true) :
    ValidA S ⟨b.map, (g, a) :: b.log⟩ where
  ws := hb.ws
  compat := hb.compat
  refs := by
    intro e he x hx
    rcases List.mem_cons.mp he with rfl | he
    · exact LinAtom.refsOKA_spec hr x hx
    · exact hb.refs e he x hx
  keys := List.nodup_cons.mpr ⟨lookup_none_not_mem hl, hb.keys⟩

/-- Moving to a well-scoped compatible extension keeps alias-aware validity: reachability is
monotone (`Reach.extends`), though representatives may change. -/
theorem ValidA.extend {b : Branch} (hb : b.ValidA S) {D' : DecisionMap}
    (hws : D'.WellScoped) (hC : Compatible S D') (hsub : ∀ e ∈ b.map, e ∈ D') :
    ValidA S ⟨D', b.log⟩ where
  ws := hws
  compat := hC
  refs := fun e he x hx =>
    ⟨Reach.extends hb.ws hws hsub (hb.refs e he x hx).1, (hb.refs e he x hx).2⟩
  keys := hb.keys

end Branch

/-- **R2.** Under every valuation that holds for an alias-aware valid branch, each reference of an
admitted atom is a node of the valuation's tree (`Defined`), has the value of its representative,
and decodes as a number. -/
theorem refsOKA_reads {S : TypingCtx} {b : Branch} (hV : b.ValidA S) {σ : Valuation}
    (hH : b.Holds S σ) {a : LinAtom} (hr : a.refsOKA S b.map = true) :
    ∀ x ∈ a.refs, Defined σ x ∧ σ (b.map.canon x) = σ x ∧ ∃ n, N.L.decode (σ x) = some n := by
  intro x hx
  obtain ⟨hre, hty⟩ := LinAtom.refsOKA_spec hr x hx
  obtain ⟨hd, he⟩ := canon_value hV.ws hH.coherent hH.sat hre
  exact ⟨hd, he, N.L.decode_of_matchesTypeCode (hH.wellTyped x .nat hty)⟩

/-- R2 for the logged atoms of a branch. -/
theorem Branch.ValidA.reads {S : TypingCtx} {b : Branch} (hV : b.ValidA S) {σ : Valuation}
    (hH : b.Holds S σ) : ∀ e ∈ b.log, ∀ x ∈ e.2.refs,
      Defined σ x ∧ σ (b.map.canon x) = σ x ∧ ∃ n, N.L.decode (σ x) = some n :=
  fun e he => refsOKA_reads hV hH (LinAtom.refsOKA_of (hV.refs e he))

/-! ### The children -/

section Children

variable {α : Type} (S : TypingCtx)

/-- The children of a branch node, with alias-aware admission. -/
def bchildrenA (b : Branch) : BProbe α → List Branch
  | .need i ars => (branchMaps i b.map 0 ars).map fun D => ⟨D, b.log⟩
  | .assume _ D' => [⟨D', b.log⟩]
  | .post g a => if a.refsOKA S b.map then [⟨b.map, (g, a) :: b.log⟩] else []
  | _ => []

/-- Whether a probe is refused, with alias-aware admission. -/
def refusedPA (b : Branch) : BProbe α → Bool
  | .post _ a => !a.refsOKA S b.map
  | .clash _ _ => true
  | _ => false

/-- **X7 for the children.** On a well-scoped map without aliases they are the present children. -/
theorem bchildrenA_eq {b : Branch} (hD : b.map.WellScoped) (h : b.map.hasAlias = false)
    (p : BProbe α) : bchildrenA S b p = bchildren S b p := by
  cases p <;> simp [bchildrenA, bchildren, LinAtom.refsOKA_eq_refsOK hD h]

theorem refusedPA_eq {b : Branch} (hD : b.map.WellScoped) (h : b.map.hasAlias = false)
    (p : BProbe α) : refusedPA S b p = refusedP S b p := by
  cases p <;> simp [refusedPA, refusedP, LinAtom.refsOKA_eq_refsOK hD h]

/-- Alias-aware admission refuses no more than the present one. -/
theorem refusedPA_le {b : Branch} (hD : b.map.WellScoped) {p : BProbe α}
    (h : refusedPA S b p = true) : refusedP S b p = true := by
  cases p <;> simp_all [refusedPA, refusedP]
  rename_i g a
  cases hr : a.refsOK S b.map
  · rfl
  · rw [LinAtom.refsOKA_of_refsOK hD hr] at h; cases h

/-- Without aliases, `reachB` is `scopedInB` on a well-scoped map. -/
theorem reachB_eq_scopedInB {D : DecisionMap} (hD : D.WellScoped) (h : D.hasAlias = false) (x : ID) :
    D.reachB [] x = D.scopedInB x := by
  cases hr : D.reachB [] x <;> cases hs : D.scopedInB x <;> try rfl
  · exact absurd (reachB_complete D x ((reach_iff_scopedIn hD h x).mpr (scopedInB_sound D x hs)))
      (by simp [hr])
  · exact absurd (scopedInB_complete D x ((reach_iff_scopedIn hD h x).mp (reachB_sound D [] x hr)))
      (by simp [hs])

/-- The reason a probe is refused, with alias-aware admission: a dead field when a reference is
not reachable, otherwise a wrong type; a clash as before. -/
def refusalOfA (b : Branch) : BProbe α → Option RefusalReason
  | .post _ a =>
    if a.refsOKA S b.map then none
    else if a.refs.all (b.map.reachB []) then some .wrongType else some .deadField
  | .clash _ _ => some .clash
  | _ => none

theorem refusalOfA_eq {b : Branch} (hD : b.map.WellScoped) (h : b.map.hasAlias = false)
    (p : BProbe α) : refusalOfA S b p = refusalOf S b p := by
  cases p <;> simp [refusalOfA, refusalOf, LinAtom.refsOKA_eq_refsOK hD h,
    reachB_eq_scopedInB hD h]

/-- Record a node's probe, with alias-aware refusals. -/
def brecordA (b : Branch) (r : BResult α) (p : BProbe α) : BResult α :=
  let refused := (refusalOfA S b p).toList.map (⟨keyOf p, ·⟩) ++ r.refused
  match p with
  | .value v => ⟨⟨v, b⟩ :: r.answers, r.flags, refused, r.nodes + 1⟩
  | .cut => ⟨r.answers, { r.flags with narrowingCut := true }, refused, r.nodes + 1⟩
  | _ => ⟨r.answers, r.flags, refused, r.nodes + 1⟩

theorem brecordA_eq {b : Branch} (hD : b.map.WellScoped) (h : b.map.hasAlias = false)
    (r : BResult α) (p : BProbe α) : brecordA S b r p = brecord S b r p := by
  simp only [brecordA, brecord, refusalOfA_eq S hD h]
  rfl

/-- **The prototype search (S6)**: `bbfs` with alias-aware children and refusals. Not used by any
run; it exists to test the matrix end to end. -/
def bbfsA [NonDet α] [Normalize α] {β : Type} [Semantics α β] [Agrees α β] [Completes α β]
    [TermTyping α β] [BranchTerm α β] (t : α) : Nat → List Branch → List Branch → BResult α →
    BResult α
  | 0, [], [], r => r
  | 0, _, _, r => { r with flags := { r.flags with budgetCut := true } }
  | b + 1, B :: front, back, r =>
    let p := BranchTerm.bprobe B t
    bbfsA t b front ((bchildrenA S B p).reverse ++ back) (brecordA S B r p)
  | b + 1, [], back, r =>
    match back.reverse with
    | [] => r
    | B :: front =>
      let p := BranchTerm.bprobe B t
      bbfsA t b front (bchildrenA S B p).reverse (brecordA S B r p)

variable {β : Type} [NonDet α] [Normalize α] [Semantics α β] [Agrees α β] [Completes α β]
  [TermTyping α β] [BranchTerm α β] {S}

/-- **R3.** The alias-aware children of an alias-aware valid branch of a good, typed term are
alias-aware valid. -/
theorem bchildrenA_valid {t : α} (hG : Completes.Good t) (ht : TermTyping.Typed S t)
    {b : Branch} (hb : b.ValidA S) : ∀ b' ∈ bchildrenA S b (BranchTerm.bprobe b t), b'.ValidA S := by
  intro b' hb'
  rcases BranchTerm.bprobe_cases b t with ⟨g, a, h, hl⟩ | ⟨g, a, a', h, _, _⟩ | h
  · rw [h] at hb'
    simp only [bchildrenA] at hb'
    split at hb'
    · rename_i hr
      rw [List.mem_singleton.mp hb']
      exact hb.post hl hr
    · cases hb'
  · rw [h] at hb'; cases hb'
  · rw [h] at hb'
    generalize hq : Normalize.probe b.map (BranchTerm.erase t) = q at h hb'
    have hws := Completes.children_ws (BranchTerm.erase_good hG) hb.ws
    have hok := TermTyping.probe_ok hb.compat (BranchTerm.erase_typed (S := S) ht)
    rw [hq] at hws hok
    have hC := children_compatible hb.compat hok
    cases q with
    | need i ars =>
      simp only [BProbe.lift, bchildrenA, List.mem_map] at hb'
      obtain ⟨D', hD', rfl⟩ := hb'
      exact hb.extend (hws D' (by simpa [children] using hD'))
        (hC D' (by simpa [children] using hD')) (extends_sub (branchMaps_extends 0 ars D' hD'))
    | assume j D' =>
      simp only [BProbe.lift, bchildrenA, List.mem_singleton] at hb'
      subst hb'
      exact hb.extend (hws D' (by simp [children])) (hC D' (by simp [children]))
        (extends_sub (BranchTerm.assume_extends b h))
    | value _ => simp [BProbe.lift, bchildrenA] at hb'
    | fail => simp [BProbe.lift, bchildrenA] at hb'
    | cut => simp [BProbe.lift, bchildrenA] at hb'

end Children

/-! ## S6.3: the store through representatives (X3, X4, R4, R5) -/

/-- Rename the references of an atom. -/
def LinAtom.rename (f : ID → ID) (a : LinAtom) : LinAtom :=
  { a with terms := a.terms.map fun p => (f p.1, p.2) }

theorem LinAtom.refs_rename (f : ID → ID) (a : LinAtom) : (a.rename f).refs = a.refs.map f := by
  simp [rename, refs, Function.comp_def]

theorem sumRead_rename (read : ID → Option Nat) (f : ID → ID) :
    ∀ ts : List (ID × Int), (∀ p ∈ ts, read (f p.1) = read p.1) →
      LinAtom.sumRead read (ts.map fun p => (f p.1, p.2)) = LinAtom.sumRead read ts
  | [], _ => rfl
  | (x, c) :: ts, h => by
    simp only [List.map_cons, LinAtom.sumRead]
    rw [h (x, c) List.mem_cons_self,
      sumRead_rename read f ts (fun p hp => h p (List.mem_cons_of_mem _ hp))]

/-- Renaming by a map that keeps the value of every reference keeps the truth of the atom. -/
theorem LinAtom.truth_rename {σ : Valuation} {f : ID → ID} {a : LinAtom}
    (h : ∀ x ∈ a.refs, σ (f x) = σ x) : (a.rename f).truth σ = a.truth σ := by
  simp only [truth, truthR, rename]
  rw [sumRead_rename _ f a.terms (fun p hp => by
    rw [h p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)])]

/-- **X4.** The log read through the representatives of `D`: payloads renamed, keys kept. -/
def AtomLog.canonize (D : DecisionMap) (A : AtomLog) : AtomLog :=
  A.map fun e => (e.1, e.2.rename D.canon)

theorem AtomLog.keys_canonize (D : DecisionMap) (A : AtomLog) :
    (A.canonize D).map Prod.fst = A.map Prod.fst := by
  simp [canonize, Function.comp_def]

/-- **The store through representatives (X4)**: the exact store of the canonized log's columns. -/
def exactStoreA (S : TypingCtx) (D : DecisionMap) (A : AtomLog) : Option ExactStore :=
  exactStore S D (A.canonize D).cols

section Store

variable {S : TypingCtx}

/-- An alias-aware valid branch, with its log read through the representatives, is a valid branch
in the present sense. -/
theorem Branch.ValidA.canonize {b : Branch} (hV : b.ValidA S) :
    Branch.Valid S ⟨b.map, b.log.canonize b.map⟩ where
  ws := hV.ws
  compat := hV.compat
  refs := by
    intro e he x hx
    simp only [AtomLog.canonize, List.mem_map] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    rw [LinAtom.refs_rename] at hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hre, hty⟩ := hV.refs e₀ he₀ x₀ hx₀
    exact ⟨canon_scopedIn hV.ws hre, by rw [canon_typeCode hV.compat]; exact hty⟩
  keys := by rw [AtomLog.keys_canonize]; exact hV.keys

/-- The truth of the canonized log is the truth of the raw log, under every coherent valuation that
satisfies a well-scoped map in which every reference is reachable. -/
theorem allTrue_canonize_iff {D : DecisionMap} (hD : D.WellScoped) {A : AtomLog}
    (hR : ∀ e ∈ A, ∀ x ∈ e.2.refs, D.Reach [] x) {σ : Valuation} (hc : Coherent σ) (hs : σ ⊨ D) :
    (A.canonize D).AllTrue σ ↔ A.AllTrue σ := by
  have key : ∀ e ∈ A, (e.2.rename D.canon).truth σ = e.2.truth σ := fun e he =>
    LinAtom.truth_rename fun x hx => (canon_value hD hc hs (hR e he x hx)).2
  constructor
  · intro h e he
    rw [← key e he]
    exact h _ (List.mem_map.mpr ⟨e, he, rfl⟩)
  · intro h e he
    simp only [AtomLog.canonize, List.mem_map] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    rw [key e₀ he₀]
    exact h e₀ he₀

/-- **R4, existence.** For every alias-aware valid branch the store through representatives is built. -/
theorem exactStoreA_of_validA {b : Branch} (hV : b.ValidA S) :
    ∃ E, exactStoreA S b.map b.log = some E :=
  exactStore_of_valid hV.canonize

/-- **R4, soundness.** A valuation that holds for an alias-aware valid branch reads, on the store's
(canonical) columns, a model of the store and of the canonized log's atoms. -/
theorem exactStoreA_sound {b : Branch} (hV : b.ValidA S) {σ : Valuation} (hH : b.Holds S σ)
    {E : ExactStore} (hE : exactStoreA S b.map b.log = some E) :
    Linear.Models (envAt σ E.cols) (E.atoms ++ (b.log.canonize b.map).toAtoms) :=
  holds_store_model hE hH.coherent hH.sat
    ((allTrue_canonize_iff hV.ws (fun e he x hx => (hV.refs e he x hx).1) hH.coherent hH.sat).mpr
      hH.atoms)

/-- **R4, completeness.** A model of the store and of the canonized log's atoms gives one coherent
valuation that satisfies the map, makes the **raw** log true, and reads each canonical column as the
model does. -/
theorem exactStoreA_complete {b : Branch} (hV : b.ValidA S) {E : ExactStore}
    (hE : exactStoreA S b.map b.log = some E) {ρ : Nat → Int}
    (hm : Linear.Models ρ (E.atoms ++ (b.log.canonize b.map).toAtoms)) :
    ∃ σ, Coherent σ ∧ (σ ⊨ b.map) ∧ b.log.AllTrue σ ∧
      ∀ k, k < (b.log.canonize b.map).cols.length → envAt σ (b.log.canonize b.map).cols k = ρ k := by
  obtain ⟨hmE, hmA⟩ := models_append.mp hm
  obtain ⟨σ, hσ, hsD, hN, henv⟩ := exactStore_complete hV.ws hE hmE
  have hA : (b.log.canonize b.map).AllTrue σ :=
    AtomLog.true_iff.mpr ⟨hN, (models_congr (AtomLog.atomsWithin _) henv).mpr hmA⟩
  exact ⟨σ, hσ, hsD,
    (allTrue_canonize_iff hV.ws (fun e he x hx => (hV.refs e he x hx).1) hσ hsD).mp hA, henv⟩

/-- **R4, the law.** The store through representatives and the canonized atoms have a model exactly
when one coherent valuation satisfies the map and makes the raw log true. -/
theorem exactStoreA_law {b : Branch} (hV : b.ValidA S) {E : ExactStore}
    (hE : exactStoreA S b.map b.log = some E) :
    (∃ ρ, Linear.Models ρ (E.atoms ++ (b.log.canonize b.map).toAtoms)) ↔
      ∃ σ, Coherent σ ∧ (σ ⊨ b.map) ∧ b.log.AllTrue σ := by
  constructor
  · rintro ⟨ρ, hm⟩
    obtain ⟨σ, hσ, hs, hA, -⟩ := exactStoreA_complete hV hE hm
    exact ⟨σ, hσ, hs, hA⟩
  · rintro ⟨σ, hσ, hs, hA⟩
    have hA' := (allTrue_canonize_iff hV.ws (fun e he x hx => (hV.refs e he x hx).1) hσ hs).mpr hA
    obtain ⟨hN, -⟩ := AtomLog.true_iff.mp hA'
    exact ⟨_, holds_store_model hE hσ hs hA'⟩

/-! ### R5: stability -/

/-- Canonizing at an earlier map and then at a later well-scoped one is canonizing at the later one. -/
theorem AtomLog.canonize_extends {D D' : DecisionMap} (hD' : D'.WellScoped) (hsub : ∀ e ∈ D, e ∈ D')
    (A : AtomLog) : (A.canonize D).canonize D' = A.canonize D' := by
  simp only [AtomLog.canonize, List.map_map]
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply, LinAtom.rename, List.map_map]
  congr 2
  apply List.map_congr_left
  intro p _
  simp [canon_extends hD' hsub]

/-- **R5, stability (X4).** For posts admitted at a map `D`, and any later well-scoped extension
`D'` (a later alias may change representatives): under every coherent valuation that satisfies `D'`,
the raw log, its reading through the representatives of `D` and its reading through those of `D'`
are true together. So the set of assignments the log denotes does not depend on when the store is
built, and the store built at `D'` has exactly the models of the store built at `D`, restricted to
`D'` (`exactStoreA_law` at both maps). -/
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
theorem Branch.ValidA.stable {b : Branch} (hV : b.ValidA S) {D' : DecisionMap}
    (hws : D'.WellScoped) (hC : Compatible S D') (hsub : ∀ e ∈ b.map, e ∈ D') {σ : Valuation} :
    Branch.ValidA S ⟨D', b.log⟩ ∧ (Branch.Holds S σ ⟨D', b.log⟩ → Branch.Holds S σ b) :=
  ⟨hV.extend hws hC hsub, fun h => ⟨h.coherent, h.wellTyped, fun e he => h.sat e (hsub e he), h.atoms⟩⟩

/-! ### The leaf check through representatives: certificate replay -/

/-- **The leaf check through representatives**: the present leaf check (K8) on the log read through
the representatives of the branch's map. -/
def leafLabelA (S : TypingCtx) (solver : List Atom → Verdict) (credit : Nat) (b : Branch) :
    Option BLabel :=
  leafLabel S solver credit ⟨b.map, b.log.canonize b.map⟩

/-- **Certificate replay (X4).** A branch the leaf check through representatives drops has no
valuation that holds for it: the closing certificate is checked on the canonized store, and the raw
log is true exactly when the canonized one is. -/
theorem leafLabelA_none {solver : List Atom → Verdict} {credit : Nat} {b : Branch}
    (hV : b.ValidA S) (h : leafLabelA S solver credit b = none) {σ : Valuation} :
    ¬ b.Holds S σ := by
  intro hH
  have hA' := (allTrue_canonize_iff hV.ws (fun e he x hx => (hV.refs e he x hx).1) hH.coherent
    hH.sat).mpr hH.atoms
  obtain ⟨l, hl⟩ := leafLabel_some (S := S) (solver := solver) (credit := credit)
    (b := ⟨b.map, b.log.canonize b.map⟩) hH.coherent hH.sat hA'
  unfold leafLabelA at h
  rw [hl] at h
  cases h

end Store

/-! ## X7: agreement of the store -/

/-- Without aliases, canonizing changes nothing. -/
theorem AtomLog.canonize_noAlias {D : DecisionMap} (h : D.hasAlias = false) (A : AtomLog) :
    A.canonize D = A := by
  simp only [AtomLog.canonize, LinAtom.rename, canon_noAlias h]
  conv => rhs; rw [← List.map_id A]
  apply List.map_congr_left
  intro e _
  simp

/-- **X7 for the store.** Without aliases the store through representatives is the present store. -/
theorem exactStoreA_noAlias {S : TypingCtx} {D : DecisionMap} (h : D.hasAlias = false) (A : AtomLog) :
    exactStoreA S D A = exactStore S D A.cols := by
  simp [exactStoreA, AtomLog.canonize_noAlias h]

/-! ## Axioms (pinned) -/

/-- info: 'KicsLean.bchildrenA_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bchildrenA_valid
/-- info: 'KicsLean.exactStoreA_law' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms exactStoreA_law
/-- info: 'KicsLean.LinAtom.refsOKA' does not depend on any axioms -/
#guard_msgs in #print axioms LinAtom.refsOKA
/-- info: 'KicsLean.canon_ends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms canon_ends
/-- info: 'KicsLean.canon_value_dead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms canon_value_dead
/-- info: 'KicsLean.refsOKA_reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms refsOKA_reads
/-- info: 'KicsLean.Branch.validA_iff_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Branch.validA_iff_valid
/-- info: 'KicsLean.allTrue_canonize_stable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms allTrue_canonize_stable
/-- info: 'KicsLean.leafLabelA_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms leafLabelA_none
/-- info: 'KicsLean.bbfsA' does not depend on any axioms -/
#guard_msgs in #print axioms bbfsA

end KicsLean
