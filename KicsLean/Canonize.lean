import KicsLean.AtomTheory
import KicsLean.Goodness
theorem CleapLibraryModule.KicsLean.Canonize.runtime : True := trivial

/-!
# KicsLean.Canonize: reading a log through representatives, and the column map (step S7)

doc/TASK-S7.md S7.1 (Z2), X1, X3, X4; doc/DESIGN.md Q27, D36. Moved here from the prototype of
step S6 (`KicsLean.AliasBranch`), below the branch, so that the branch search reads its log through
representatives (S7.2).

**Representatives.** The representative of an ID is `DecisionMap.canon`: it follows alias decisions,
and for a field it takes the field of its parent's representative. Under every coherent valuation
that satisfies a well-scoped map, a **reachable** ID (G9's `Reach`) has its representative's value
(`canon_value`; for a dead field the law is false, `KicsLean.canon_value_dead`).

**The canonized log (X3, X4).** The log keeps raw payloads. `AtomLog.canonize D A` renames every
reference by `D.canon`, keys kept; when every reference is reachable, the raw log and the canonized
one are true together (`allTrue_canonize_iff`). The store of a branch is built from the canonized
log's columns.

**The column map and the expansion of a model (S7.1, X1, Z2).** Two raw columns may have one
representative, and the canonical columns may be in another order than the raw ones. The public
model stays a vector over the **raw** columns (`ModelCert σ b.log.cols m` in `Certified`), so the
search expands a model of the canonical store: `colMap D A` sends raw column `k` to the position of
its representative among the canonical columns (total: `colMap_lt`), and `expand D A m` reads `m`
through it, followed by `m`'s entries past the canonical columns (the store's private columns, kept
so that the expansion is the identity on a map without aliases: `expand_noAlias`). `expand_cert`
(Z2): a model `m` that the valuation reads on the canonical columns is, expanded, read by the same
valuation on the raw columns.
-/

namespace KicsLean

open DecisionMap Linear

/-! ## Representatives -/

section Canon

variable {D : DecisionMap}

/-- **It keeps the value** of a reachable ID, under every coherent valuation satisfying the map. -/
theorem canon_value (hD : D.WellScoped) {σ : Valuation} (hc : Coherent σ) (hs : σ ⊨ D) {i : ID}
    (hi : D.Reach [] i) : Defined σ i ∧ σ (D.canon i) = σ i :=
  ⟨Reach.defined hD hc hs hi, Reach.canon_eq hD hc hs hi⟩

/-- The representative of a reachable ID is in the raw scope. -/
theorem canon_scopedIn (hD : D.WellScoped) {i : ID} (hi : D.Reach [] i) : D.ScopedIn (D.canon i) :=
  Reach.scoped_canon hD rfl hi

/-- `scopedInB` is complete. -/
theorem scopedInB_complete (D : DecisionMap) : ∀ i, D.ScopedIn i → D.scopedInB i = true
  | .prog _, _ => rfl
  | .arg t p, ⟨hp, k, a, hm, ht⟩ => by
    simp only [DecisionMap.scopedInB, Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
    exact ⟨scopedInB_complete D p hp, (p, .ctor k a), hm, rfl, by simpa using ht⟩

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

/-- Without aliases, `reachB` is `scopedInB` on a well-scoped map. -/
theorem reachB_eq_scopedInB (hD : D.WellScoped) (h : D.hasAlias = false) (x : ID) :
    D.reachB [] x = D.scopedInB x := by
  cases hr : D.reachB [] x <;> cases hs : D.scopedInB x <;> try rfl
  · exact absurd (reachB_complete D x ((reach_iff_scopedIn hD h x).mpr (scopedInB_sound D x hs)))
      (by simp [hr])
  · exact absurd (scopedInB_complete D x ((reach_iff_scopedIn hD h x).mp (reachB_sound D [] x hr)))
      (by simp [hs])

end Canon

/-! ## Admission (X2) -/

theorem LinAtom.refsOK_spec {S : TypingCtx} {D : DecisionMap} {a : LinAtom}
    (h : a.refsOK S D = true) : ∀ x ∈ a.refs, D.Reach [] x ∧ typeCodeOf S x = some .nat := by
  intro x hx
  have := List.all_eq_true.mp h x hx
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact ⟨reachB_sound D [] x this.1, this.2⟩

theorem LinAtom.refsOK_of {S : TypingCtx} {D : DecisionMap} {a : LinAtom}
    (h : ∀ x ∈ a.refs, D.Reach [] x ∧ typeCodeOf S x = some .nat) : a.refsOK S D = true := by
  apply List.all_eq_true.mpr
  intro x hx
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨reachB_complete D x (h x hx).1, (h x hx).2⟩

/-- **X5 for admission.** On a well-scoped map without aliases, admission through representatives
is the raw-scope check of steps C3a to S5. -/
theorem LinAtom.refsOK_eq_scoped {S : TypingCtx} {D : DecisionMap} (hD : D.WellScoped)
    (h : D.hasAlias = false) (a : LinAtom) : a.refsOK S D = a.refsScoped S D := by
  simp only [refsOK, refsScoped, reachB_eq_scopedInB hD h]

/-- Admission is weaker than the raw-scope check on every well-scoped map. -/
theorem LinAtom.refsOK_of_scoped {S : TypingCtx} {D : DecisionMap} (hD : D.WellScoped)
    {a : LinAtom} (h : a.refsScoped S D = true) : a.refsOK S D = true := by
  refine refsOK_of fun x hx => ?_
  have := List.all_eq_true.mp h x hx
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact ⟨ScopedIn.reach hD (scopedInB_sound D x this.1), this.2⟩

/-- **Admission is monotone (X5).** An atom admitted at a map is admitted at every well-scoped
extension of it, aliases included. -/
theorem LinAtom.refsOK_extends {S : TypingCtx} {D D' : DecisionMap} (hD : D.WellScoped)
    (hD' : D'.WellScoped) (hsub : ∀ e ∈ D, e ∈ D') {a : LinAtom} (h : a.refsOK S D = true) :
    a.refsOK S D' = true :=
  refsOK_of fun x hx =>
    ⟨Reach.extends hD hD' hsub (refsOK_spec h x hx).1, (refsOK_spec h x hx).2⟩

/-! ## The canonized log (X3, X4) -/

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

theorem AtomLog.canonize_nil (D : DecisionMap) : AtomLog.canonize D [] = [] := rfl

theorem AtomLog.refs_canonize (D : DecisionMap) (A : AtomLog) :
    (A.canonize D).refs = A.refs.map D.canon := by
  induction A with
  | nil => rfl
  | cons e A ih =>
    simp only [canonize, refs, List.map_cons, List.flatMap_cons, List.map_append] at ih ⊢
    rw [ih, LinAtom.refs_rename]

theorem AtomLog.isEmpty_canonize (D : DecisionMap) (A : AtomLog) :
    (A.canonize D).isEmpty = A.isEmpty := by
  cases A <;> rfl

/-- Without aliases, canonizing changes nothing. -/
theorem AtomLog.canonize_noAlias {D : DecisionMap} (h : D.hasAlias = false) (A : AtomLog) :
    A.canonize D = A := by
  simp only [AtomLog.canonize, LinAtom.rename, canon_noAlias h]
  conv => rhs; rw [← List.map_id A]
  apply List.map_congr_left
  intro e _
  simp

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

/-! ## S7.1: the column map and the expansion of a model (X1, Z2) -/

namespace AtomLog

/-- **The column map**: raw column `k` goes to the position of its representative among the
canonical columns. -/
def colMap (D : DecisionMap) (A : AtomLog) : List Nat :=
  A.cols.map fun x => idxIn (A.canonize D).cols (D.canon x)

/-- **The expansion of a model** of the canonical store to the raw columns: each raw column reads
its representative's entry; the entries past the canonical columns (the store's private columns)
follow unchanged. -/
def expand (D : DecisionMap) (A : AtomLog) (m : List Int) : List Int :=
  (A.colMap D).map (envOf m) ++ m.drop (A.canonize D).cols.length

theorem length_colMap (D : DecisionMap) (A : AtomLog) : (A.colMap D).length = A.cols.length := by
  simp [colMap]

/-- The representative of every raw column is a canonical column. -/
theorem canon_mem_cols (D : DecisionMap) (A : AtomLog) {x : ID} (hx : x ∈ A.cols) :
    D.canon x ∈ (A.canonize D).cols := by
  simp only [cols, mem_nubID, refs_canonize] at hx ⊢
  exact List.mem_map_of_mem hx

/-- **Z2, the column map is total**: every raw column goes to a canonical column, which is its
representative. -/
theorem colMap_lt (D : DecisionMap) (A : AtomLog) :
    ∀ k (hk : k < A.cols.length), (A.colMap D)[k]'(by rw [length_colMap]; exact hk) <
        (A.canonize D).cols.length ∧
      (A.canonize D).cols[(A.colMap D)[k]'(by rw [length_colMap]; exact hk)]? =
        some (D.canon A.cols[k]) := by
  intro k hk
  have hm := canon_mem_cols D A (List.getElem_mem hk)
  simp only [colMap, List.getElem_map]
  exact ⟨LinAtom.idxIn_lt hm, getElem?_idxIn hm⟩

/-- A reference of the log is a reference of one of its entries. -/
theorem mem_refs_of_cols {A : AtomLog} {x : ID} (hx : x ∈ A.cols) : ∃ e ∈ A, x ∈ e.2.refs := by
  simp only [cols, mem_nubID, refs] at hx
  exact List.mem_flatMap.mp hx

/-- **Z2, the expansion.** Let every reference of `A` be reachable in a well-scoped map `D`, and `σ`
be coherent and satisfy `D`. If `σ` decodes every canonical column and reads them as `m` does, then
`σ` decodes every raw column and reads them as the expansion of `m` does. -/
theorem expand_cert {D : DecisionMap} (hD : D.WellScoped) {A : AtomLog}
    (hR : ∀ e ∈ A, ∀ x ∈ e.2.refs, D.Reach [] x) {σ : Valuation} (hc : Coherent σ) (hs : σ ⊨ D)
    {m : List Int} (hN : NatAt σ (A.canonize D).cols)
    (henv : ∀ k, k < (A.canonize D).cols.length → envAt σ (A.canonize D).cols k = envOf m k) :
    NatAt σ A.cols ∧ ∀ k, k < A.cols.length → envAt σ A.cols k = envOf (A.expand D m) k := by
  have hval : ∀ x ∈ A.cols, σ (D.canon x) = σ x := fun x hx => by
    obtain ⟨e, he, hxe⟩ := mem_refs_of_cols hx
    exact (canon_value hD hc hs (hR e he x hxe)).2
  refine ⟨fun x hx => ?_, fun k hk => ?_⟩
  · rw [← hval x hx]; exact hN _ (canon_mem_cols D A hx)
  · obtain ⟨hlt, hget⟩ := colMap_lt D A k hk
    have h1 := henv _ hlt
    have hk' : k < (A.colMap D).length := by rw [length_colMap]; exact hk
    have h2 : envOf (A.expand D m) k = envOf m (A.colMap D)[k] := by
      simp only [envOf, expand]
      rw [nthD_eq, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hk'),
        List.getElem?_map, List.getElem?_eq_getElem hk']
      rfl
    rw [h2, ← h1]
    simp only [envAt, nth_eq, hget, List.getElem?_eq_getElem hk, Option.bind_some, hval _ (List.getElem_mem hk)]

/-- Without aliases the column map is the identity on positions. -/
theorem colMap_noAlias {D : DecisionMap} (h : D.hasAlias = false) (A : AtomLog) :
    A.colMap D = (List.range A.cols.length) := by
  have hn := nodup_nubID A.refs
  simp only [colMap, canonize_noAlias h, canon_noAlias h]
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_map, List.getElem_range]
  exact LinAtom.idxIn_getElem hn k _

/-- **X5 for the expansion.** Without aliases, the expansion of a model at least as long as the
columns is the model. -/
theorem expand_noAlias {D : DecisionMap} (h : D.hasAlias = false) (A : AtomLog) {m : List Int}
    (hm : A.cols.length ≤ m.length) : A.expand D m = m := by
  rw [expand, colMap_noAlias h, canonize_noAlias h]
  conv => rhs; rw [← List.take_append_drop A.cols.length m]
  congr 1
  apply List.ext_getElem (by simp; omega)
  intro k h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_take, envOf]
  simp at h1
  rw [nthD_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  rfl

/-- **I3, the raw order.** Entry `k` of the expansion is the canonical model's entry at the
representative of raw column `k`, wherever that representative sits among the canonical columns:
the expanded vector is in the raw order, whatever the canonical order. -/
theorem expand_getElem (D : DecisionMap) (A : AtomLog) (m : List Int) (k : Nat)
    (hk : k < A.cols.length) :
    (A.expand D m)[k]? = some (envOf m (idxIn (A.canonize D).cols (D.canon A.cols[k]))) := by
  have hk' : k < ((A.colMap D).map (envOf m)).length := by
    rw [List.length_map, length_colMap]; exact hk
  rw [expand, List.getElem?_append_left hk']
  simp [colMap, hk]

/-- **I4, a repeated column.** Two raw columns with one representative read one canonical entry:
their expanded entries are equal. -/
theorem expand_repeat (D : DecisionMap) (A : AtomLog) (m : List Int) {i j : Nat}
    (hi : i < A.cols.length) (hj : j < A.cols.length) (h : D.canon A.cols[i] = D.canon A.cols[j]) :
    (A.expand D m)[i]? = (A.expand D m)[j]? := by
  rw [expand_getElem D A m i hi, expand_getElem D A m j hj, h]

end AtomLog

/-! ## Axioms (pinned) -/

/-- info: 'KicsLean.AtomLog.expand_cert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AtomLog.expand_cert
/-- info: 'KicsLean.AtomLog.expand_repeat' depends on axioms: [propext] -/
#guard_msgs in #print axioms AtomLog.expand_repeat
/-- info: 'KicsLean.allTrue_canonize_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms allTrue_canonize_iff

end KicsLean
