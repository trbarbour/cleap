import KicsLean.ExactStore
theorem CleapLibraryModule.KicsLean.AtomTheory.runtime : True := trivial

/-!
# KicsLean.AtomTheory: the one module of the linear theory (step C3a, C3a.0)

doc/TASK-C3a.md K1–K3, T1; doc/DESIGN.md D37.

Everything that cases on the payload's theory lives here (K2): its truth under a valuation, its
renaming to solver columns, and the check of a column store. Elsewhere `LinAtom` is opaque: the
branch search (`KicsLean.Branch`, `KicsLean.BranchSearch`) uses only `LinAtom.truth`,
`LinAtom.refs`, `LinAtom.refsOK`, `LinAtom.toAtom` and the laws below, so a second theory later
changes this module only (Q23).

* **Truth (K3).** `truth σ a`: every referenced ID decodes as a natural number under `σ`, and
  the linear expression, with those numbers, satisfies the relation. If a referenced ID does not
  decode, the atom is false. Coherence alone does not give decoding, so the obligation is part of
  the meaning (`truth_refs`). The exact store implements this meaning; it does not define it.
* **Columns.** `toAtom cols a` renames IDs to the columns of the table `cols` (an ID's column is
  the position of its first occurrence, `idxIn`). Two occurrences of one ID add into one column.
  The table is checked: `colsOK cols a` says every referenced ID is in it.
* **T1.** With a checked table, truth is the column atom's truth in the valuation's environment
  of the table (`truth_iff`), and the column atoms mention only the table's columns
  (`toAtom_width`). `AtomLog.true_iff` lifts this to a list of logged atoms over the table of
  their references, `closed_no_truth` makes a closed column store a refutation of truth.
-/

namespace KicsLean

open Linear

namespace LinAtom

/-! ## Truth (K3) -/

/-- The IDs an atom refers to, with repetitions. -/
def refs (a : LinAtom) : List ID := a.terms.map Prod.fst

/-- `Σ c · read x` over the terms, or `none` if some ID does not read as a number. -/
def sumRead (read : ID → Option Nat) : List (ID × Int) → Option Int
  | [] => some 0
  | (x, c) :: ts => match read x, sumRead read ts with
    | some n, some s => some (c * n + s)
    | _, _ => none

/-- The relation, on the value of the expression. -/
def relHolds : LinRel → Int → Bool
  | .le, s => decide (s ≤ 0)
  | .eq, s => decide (s = 0)

/-- Truth, given how each ID reads. -/
def truthR (read : ID → Option Nat) (a : LinAtom) : Bool :=
  match sumRead read a.terms with
  | some s => relHolds a.rel (s + a.const)
  | none => false

/-- **K3. Truth of an atom under a valuation**: each referenced ID decodes as a natural number,
and the expression satisfies the relation. -/
def truth (σ : Valuation) (a : LinAtom) : Bool := a.truthR fun x => N.L.decode (σ x)

/-! ## Columns -/

/-- The linear expression of the terms over the columns of `cols`. -/
def linOf (cols : List ID) : List (ID × Int) → Lin
  | [] => ⟨[], 0⟩
  | (x, c) :: ts => ((Lin.var (idxIn cols x)).scale c).add (linOf cols ts)

/-- The column atom of `a` over the table `cols`. -/
def toAtom (cols : List ID) (a : LinAtom) : Atom :=
  match a.rel with
  | .le => .le ((linOf cols a.terms).add (Lin.const' a.const))
  | .eq => .eq ((linOf cols a.terms).add (Lin.const' a.const))

/-- The table is checked for `a`: every referenced ID has a column. -/
def colsOK (cols : List ID) (a : LinAtom) : Bool := a.refs.all cols.contains

/-- **Validity of the references (K5), through representatives (step S7, X2)**: every referenced ID
is reachable under the map (G9's `Reach`: a field's parent's **representative** carries a constructor
decision with that field) and has the type code of numbers. A field of a root decided to zero is not
reachable; a field of an aliased parent is reachable when the alias locates a decision; a pair-typed
ID has the wrong type code. -/
def refsOK (S : TypingCtx) (D : DecisionMap) (a : LinAtom) : Bool :=
  a.refs.all fun x => D.reachB [] x && typeCodeOf S x == some .nat

/-- **The raw-scope check** of steps C3a to S5: every referenced ID is in the raw scope of the map
(`ScopedIn`: a field needs a constructor decision at its parent itself). It is the precondition of
the exact store on a column list, and, on a map without aliases, the same as `refsOK`
(`LinAtom.refsOK_eq_scoped`). -/
def refsScoped (S : TypingCtx) (D : DecisionMap) (a : LinAtom) : Bool :=
  a.refs.all fun x => D.scopedInB x && typeCodeOf S x == some .nat

/-! ## Laws -/

/-- On a list without duplicates, `idxIn` finds the position of each element. -/
theorem idxIn_getElem : ∀ {U : List ID}, U.Nodup → ∀ (k : Nat) (hk : k < U.length), idxIn U U[k] = k
  | v :: vs, hn, k, hk => by
    obtain ⟨hv, hn'⟩ := List.nodup_cons.mp hn
    cases k with
    | zero => simp [idxIn]
    | succ k =>
      have hk' : k < vs.length := by simpa using hk
      have hne : v ≠ vs[k] := fun h => hv (h ▸ List.getElem_mem hk')
      simp only [idxIn, List.getElem_cons_succ, ite_eq_right hne, idxIn_getElem hn' k hk']

theorem idxIn_lt : ∀ {U : List ID} {u : ID}, u ∈ U → idxIn U u < U.length
  | v :: vs, u, h => by
    simp only [idxIn]
    by_cases e : v = u
    · rw [ite_eq_left e]; simp
    · rw [ite_eq_right e]
      have : u ∈ vs := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm e
        · exact h
      have := idxIn_lt this
      simp only [List.length_cons]; omega

/-- The environment of a table at an ID's column is the ID's number. -/
theorem envAt_idx {σ : Valuation} {cols : List ID} {x : ID} (hx : x ∈ cols) {n : Nat}
    (hn : N.L.decode (σ x) = some n) : envAt σ cols (idxIn cols x) = n := by
  simp [envAt, nth_eq, getElem?_idxIn hx, hn]

theorem sumRead_some {read : ID → Option Nat} :
    ∀ {ts : List (ID × Int)} {s : Int}, sumRead read ts = some s → ∀ x ∈ ts.map Prod.fst, (read x).isSome
  | [], _, _, x, hx => by simp at hx
  | (y, c) :: ts, s, h, x, hx => by
    simp only [sumRead] at h
    split at h
    · rename_i n s' h1 h2
      simp only [List.map_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · rw [h1]; rfl
      · exact sumRead_some h2 x hx
    · cases h

/-- **The obligation of K3**: a true atom's references all decode as numbers. -/
theorem truth_refs {σ : Valuation} {a : LinAtom} (h : a.truth σ = true) :
    ∀ x ∈ a.refs, (N.L.decode (σ x)).isSome := by
  simp only [truth, truthR] at h
  split at h
  · rename_i s hs; exact sumRead_some hs
  · cases h

theorem dot_nil (ρ : Nat → Int) : dot [] ρ = 0 := rfl

/-- The column expression evaluates to the sum the valuation reads. -/
theorem sumRead_linOf {σ : Valuation} {cols : List ID} :
    ∀ {ts : List (ID × Int)}, (∀ x ∈ ts.map Prod.fst, x ∈ cols) →
      (∀ x ∈ ts.map Prod.fst, (N.L.decode (σ x)).isSome) →
      sumRead (fun x => N.L.decode (σ x)) ts = some ((linOf cols ts).eval (envAt σ cols))
  | [], _, _ => by simp [sumRead, linOf, Lin.eval, dot_nil]
  | (x, c) :: ts, hc, hd => by
    have hx : x ∈ cols := hc x (by simp)
    have hdx := hd x (by simp)
    have ih := sumRead_linOf (ts := ts) (fun y hy => hc y (by simp [hy]))
      (fun y hy => hd y (by simp [hy]))
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hdx
    simp only [sumRead, hn, ih, linOf, Lin.eval_add, Lin.eval_scale, Lin.eval_var,
      envAt_idx hx hn]

/-- **T1, renaming.** With a checked table and references that decode, truth is the column atom's
truth in the environment of the table. -/
theorem truth_iff {σ : Valuation} {cols : List ID} {a : LinAtom} (hc : a.colsOK cols = true)
    (hd : ∀ x ∈ a.refs, (N.L.decode (σ x)).isSome) :
    a.truth σ = true ↔ (a.toAtom cols).holds (envAt σ cols) := by
  have hc' : ∀ x ∈ a.terms.map Prod.fst, x ∈ cols := fun x hx =>
    List.contains_iff_mem.mp (List.all_eq_true.mp hc x hx)
  have hs := sumRead_linOf hc' hd
  simp only [truth, truthR, hs]
  cases hr : a.rel <;>
    simp [relHolds, toAtom, hr, Atom.holds, Lin.eval_add, Lin.eval_const']

/-- Truth needs every reference to decode. -/
theorem truth_iff' {σ : Valuation} {cols : List ID} {a : LinAtom} (hc : a.colsOK cols = true) :
    a.truth σ = true ↔ (∀ x ∈ a.refs, (N.L.decode (σ x)).isSome) ∧
      (a.toAtom cols).holds (envAt σ cols) :=
  ⟨fun h => ⟨truth_refs h, (truth_iff hc (truth_refs h)).mp h⟩,
    fun ⟨hd, h⟩ => (truth_iff hc hd).mpr h⟩

theorem length_addC_le {n : Nat} : ∀ {cs ds : List Int}, cs.length ≤ n → ds.length ≤ n →
    (addC cs ds).length ≤ n
  | [], _, _, h => h
  | _ :: _, [], h, _ => h
  | c :: cs, d :: ds, h1, h2 => by
    simp only [addC, List.length_cons] at h1 h2 ⊢
    have := length_addC_le (n := n - 1) (cs := cs) (ds := ds) (by omega) (by omega)
    omega

theorem addC_nil : ∀ cs : List Int, addC cs [] = cs
  | [] => rfl
  | _ :: _ => rfl

theorem linOf_width {cols : List ID} :
    ∀ {ts : List (ID × Int)}, (∀ x ∈ ts.map Prod.fst, x ∈ cols) →
      (linOf cols ts).coeffs.length ≤ cols.length
  | [], _ => by simp [linOf]
  | (x, c) :: ts, hc => by
    have hx := idxIn_lt (hc x (by simp))
    simp only [linOf, Lin.add, Lin.scale, Lin.var]
    refine length_addC_le ?_ (linOf_width (fun y hy => hc y (by simp [hy])))
    simp only [List.length_map, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil]
    omega

/-- A column atom over a checked table mentions only the table's columns. -/
theorem toAtom_width {cols : List ID} {a : LinAtom} (hc : a.colsOK cols = true) :
    (a.toAtom cols).lin.coeffs.length ≤ cols.length := by
  have hc' : ∀ x ∈ a.terms.map Prod.fst, x ∈ cols := fun x hx =>
    List.contains_iff_mem.mp (List.all_eq_true.mp hc x hx)
  have h := linOf_width hc'
  cases hr : a.rel <;>
    simpa [toAtom, hr, Atom.lin, Lin.add, Lin.const', addC_nil] using h

end LinAtom

/-! ## Logs of atoms -/

/-- A path-local log: guard keys and the atoms they assert (K4). -/
abbrev AtomLog := List (ID × LinAtom)

namespace AtomLog

/-- Every reference of the log, in order, with repetitions. -/
def refs (A : AtomLog) : List ID := A.flatMap fun e => e.2.refs

/-- The column table of a log: its references, each once, in order of first occurrence. -/
def cols (A : AtomLog) : List ID := Linear.nubID A.refs

/-- The column atoms of a log over its table. -/
def toAtoms (A : AtomLog) : List Atom := A.map fun e => e.2.toAtom A.cols

/-- Every logged atom is true under `σ` (part of `Holds`, K6). -/
def AllTrue (σ : Valuation) (A : AtomLog) : Prop := ∀ e ∈ A, e.2.truth σ = true

theorem colsOK {A : AtomLog} : ∀ e ∈ A, e.2.colsOK A.cols = true := by
  intro e he
  refine List.all_eq_true.mpr fun x hx => List.contains_iff_mem.mpr ?_
  exact Linear.mem_nubID.mpr (List.mem_flatMap.mpr ⟨e, he, hx⟩)

/-- The log's column atoms mention only its table's columns. -/
theorem atomsWithin (A : AtomLog) : Linear.atomsWithin A.cols.length A.toAtoms = true := by
  refine List.all_eq_true.mpr fun a ha => decide_eq_true ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
  exact LinAtom.toAtom_width (colsOK e he)

/-- **T1 for a log.** Every logged atom is true iff every reference decodes and the column atoms
hold in the valuation's environment of the table. -/
theorem true_iff {σ : Valuation} {A : AtomLog} :
    A.AllTrue σ ↔ NatAt σ A.cols ∧ Linear.Models (envAt σ A.cols) A.toAtoms := by
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun a ha => ?_⟩
    · obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp (Linear.mem_nubID.mp hx)
      exact LinAtom.truth_refs (h e he) x hx
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      exact ((LinAtom.truth_iff' (colsOK e he)).mp (h e he)).2
  · rintro ⟨hN, hM⟩ e he
    refine (LinAtom.truth_iff' (colsOK e he)).mpr ⟨fun x hx => ?_, hM _ (List.mem_map_of_mem he)⟩
    exact hN x (Linear.mem_nubID.mpr (List.mem_flatMap.mpr ⟨e, he, hx⟩))

theorem true_nil (σ : Valuation) : AtomLog.AllTrue σ [] := fun _ h => by cases h

theorem true_cons {σ : Valuation} {e : ID × LinAtom} {A : AtomLog} :
    AtomLog.AllTrue σ (e :: A) ↔ e.2.truth σ = true ∧ AtomLog.AllTrue σ A :=
  ⟨fun h => ⟨h e List.mem_cons_self, fun e' he' => h e' (List.mem_cons_of_mem _ he')⟩,
    fun ⟨h1, h2⟩ e' he' => by
      rcases List.mem_cons.mp he' with rfl | he'
      · exact h1
      · exact h2 e' he'⟩

end AtomLog

/-! ## Checking a log at a leaf -/

section Check

variable {S : TypingCtx}

/-- **T1, the check.** If the checked driver closes every leaf of the exact store of the log's
references together with the log's column atoms, no coherent valuation that satisfies the map
makes every logged atom true. -/
theorem closed_no_truth (solver : List Atom → Verdict) (fuel : Nat) {D : DecisionMap} {A : AtomLog}
    {E : ExactStore} (hE : exactStore S D A.cols = some E)
    (hall : (solve solver fuel (E.atoms ++ A.toAtoms)).all Leaf.isClosed = true)
    {σ : Valuation} (hσ : Coherent σ) (hD : σ ⊨ D) : ¬ A.AllTrue σ := by
  intro hA
  obtain ⟨hN, hM⟩ := AtomLog.true_iff.mp hA
  obtain ⟨hm, hagree⟩ := exactStore_sound hσ hD hN hE
  exact solve_all_closed solver hall _
    (models_append.mpr ⟨hm, (models_congr A.atomsWithin hagree).mpr hM⟩)

end Check

/-! ## Axioms (pinned) -/

/-- info: 'KicsLean.LinAtom.truth_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LinAtom.truth_iff
/-- info: 'KicsLean.AtomLog.true_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AtomLog.true_iff
/-- info: 'KicsLean.closed_no_truth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms closed_no_truth
/-- info: 'KicsLean.LinAtom.truth' does not depend on any axioms -/
#guard_msgs in #print axioms LinAtom.truth
/-- info: 'KicsLean.LinAtom.toAtom' does not depend on any axioms -/
#guard_msgs in #print axioms LinAtom.toAtom

end KicsLean
