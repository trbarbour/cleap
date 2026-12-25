import Cleap.Bridge.REP13Rename
import Cleap.Bridge.REP19Label

/-!
# Cleap.Bridge.REP25Label: a renaming of roots and the solver's label (step REP25)

doc/TASK-LEAN-AFTER-554.md, "REP25". REP13 showed that the search commutes with a bijection of root names, and left the leaf
check out. Here the leaf check follows, on the definitions that run.

* **The solver gets the same store.** Interning only compares names. So the columns of the renamed branch are the renamed columns
  in the same order, and the column atoms are *equal* (`exactStore_ren`, `store_ren`).
* **So the label is equal**, the point included, for **every** solver and at **every** credit (`leafLabel_ren`). No premise on the
  branch: not typed, not valid, not even well-scoped. Entry `k` of a point belongs to the renamed column `k` (`cols_ren`), and a name
  that the renaming fixes keeps its value (`read_visible`).
* **The typing context must follow.** With another context the branch keeps its label or becomes unresolved, never anything else
  (`label_context`): the context can only stop the store from being built.
* **Two branches that agree only up to a renaming** (`SameUpTo`, `AtomsUpTo`) get what REP19 gives for branches with the same names,
  and not more (`upTo_found`, `upTo_opposed`, `atoms_dropped`, `atoms_found`).
-/

namespace Cleap.REP25

open KicsLean KicsLean.Linear KicsLean.DecisionMap
open Cleap.REP10 Cleap.REP13 Cleap.REP19

variable {ρ : Renaming}

/-! ## Tables of names -/

theorem contains_ren (L : List ID) (x : ID) : (L.map (ren ρ)).contains (ren ρ x) = L.contains x := by
  rw [Bool.eq_iff_iff]
  simp only [List.contains_iff_mem, List.mem_map]
  exact ⟨fun ⟨y, m, e⟩ => (ren_inj ρ).mp e ▸ m, fun m => ⟨x, m, rfl⟩⟩

theorem nubID_ren : ∀ L : List ID, nubID (L.map (ren ρ)) = (nubID L).map (ren ρ)
  | [] => rfl
  | v :: vs => by
    simp only [List.map_cons, nubID, contains_ren, nubID_ren vs]
    split <;> rfl

theorem dedupAux_ren : ∀ seen L : List ID, dedupAux (seen.map (ren ρ)) (L.map (ren ρ)) = (dedupAux seen L).map (ren ρ)
  | _, [] => rfl
  | seen, v :: vs => by
    have h := dedupAux_ren (v :: seen) vs
    simp only [List.map_cons] at h
    simp only [List.map_cons, dedupAux, contains_ren, dedupAux_ren seen vs, h]
    split <;> rfl

theorem idxIn_ren (x : ID) : ∀ L : List ID, idxIn (L.map (ren ρ)) (ren ρ x) = idxIn L x
  | [] => rfl
  | v :: vs => by simp only [List.map_cons, idxIn, ren_inj, idxIn_ren x vs]

theorem nodup_map_ren {L : List ID} : (L.map (ren ρ)).Nodup ↔ L.Nodup := by
  simp only [List.Nodup, List.pairwise_map, ne_eq, ren_inj]

theorem lookupDec_ren (D : DecisionMap) (x : ID) : lookupDec (ren ρ x) (renM ρ D) = (lookupDec x D).map (renD ρ) := by
  rw [lookupDec_eq, lookupDec_eq, lookup_ren]

theorem chainF_ren (D : DecisionMap) : ∀ (f : Nat) (x : ID), chainF (renM ρ D) f (ren ρ x) = (chainF D f x).map (ren ρ)
  | 0, _ => rfl
  | f + 1, x => by
    simp only [chainF, lookupDec_ren, List.map_cons]
    refine congrArg _ ?_
    cases lookupDec x D with
    | none => rfl
    | some d => cases d with
      | «alias» j => exact chainF_ren D f j
      | ctor k a =>
        simp only [Option.map_some, renD]
        split
        · rename_i e; cases e
        · rename_i e; cases e; exact chainF_ren D f (.arg 0 x)
        · rfl

/-- **The table of columns is the renamed table, in the same order.** -/
theorem interned_ren (D : DecisionMap) (V : List ID) : interned (renM ρ D) (V.map (ren ρ)) = (interned D V).map (ren ρ) := by
  simp only [interned, List.map_append, length_ren]
  refine congrArg _ (Eq.trans (congrArg _ ?_) (dedupAux_ren _ _))
  rw [List.flatMap_map, List.map_flatMap]
  exact congrArg (List.flatMap · V) (funext fun x => chainF_ren D _ x)

/-! ## The exact store -/

theorem scopedInB_ren (D : DecisionMap) : ∀ x : ID, DecisionMap.scopedInB (renM ρ D) (ren ρ x) = D.scopedInB x
  | .prog _ => rfl
  | .arg t p => by
    simp only [ren, DecisionMap.scopedInB, scopedInB_ren D p]
    refine congrArg (D.scopedInB p && ·) ?_
    simp only [renM, List.any_map]
    refine congrArg (List.any D) (funext fun e => ?_)
    obtain ⟨i, d⟩ := e
    simp only [Function.comp, renE, beq_ren]
    cases d <;> rfl

theorem entryOK_ren (D : DecisionMap) (U : List ID) (x : ID) :
    entryOK (renM ρ D) (U.map (ren ρ)) (ren ρ x) = entryOK D U x := by
  simp only [entryOK, lookupDec_ren]
  cases lookupDec x D with
  | none => rfl
  | some d => cases d with
    | «alias» j => exact contains_ren U j
    | ctor k a =>
      simp only [Option.map_some, renD]
      have := contains_ren (ρ := ρ) U (.arg 0 x)
      split <;> first | rfl | (rename_i e; cases e <;> first | rfl | exact this)

theorem entryAtoms_ren (D : DecisionMap) (U : List ID) (x : ID) :
    entryAtoms (renM ρ D) (U.map (ren ρ)) (ren ρ x) = entryAtoms D U x := by
  simp only [entryAtoms, lookupDec_ren, idxIn_ren]
  refine congrArg _ ?_
  have := idxIn_ren (ρ := ρ) (.arg 0 x) U
  simp only [ren] at this
  cases lookupDec x D with
  | none => rfl
  | some d => cases d with
    | «alias» j => simp only [Option.map_some, renD, idxIn_ren]
    | ctor k a =>
      simp only [Option.map_some, renD, this]
      split <;> first | rfl | (rename_i e; cases e <;> rfl)

theorem exactOK_ren (S : TypingCtx) (D : DecisionMap) (V : List ID) :
    exactOK (renS ρ S) (renM ρ D) (V.map (ren ρ)) = exactOK S D V := by
  simp only [exactOK, interned_ren, List.all_map, Function.comp_def, scopedInB_ren, typeCodeOf_ren, entryOK_ren, nodup_map_ren]

/-- **The exact store of the renamed names**: the columns are renamed, and the atoms are the same. -/
theorem exactStore_ren (S : TypingCtx) (D : DecisionMap) (V : List ID) : exactStore (renS ρ S) (renM ρ D) (V.map (ren ρ)) =
    (exactStore S D V).map fun E => ⟨E.cols.map (ren ρ), E.atoms⟩ := by
  simp only [exactStore, exactOK_ren, interned_ren, nubID_ren, List.flatMap_map, entryAtoms_ren]
  split <;> rfl

/-! ## The log's columns -/

theorem logRefs_ren (A : AtomLog) : AtomLog.refs (renL ρ A) = A.refs.map (ren ρ) := by
  simp only [AtomLog.refs, renL, List.flatMap_map, List.map_flatMap, refs_ren]

/-- **The columns of a renamed log**: the same places, with the new names. -/
theorem cols_ren (A : AtomLog) : AtomLog.cols (renL ρ A) = A.cols.map (ren ρ) := by
  simp only [AtomLog.cols, logRefs_ren, nubID_ren]

theorem linOf_ren (V : List ID) : ∀ ts : List (ID × Int),
    LinAtom.linOf (V.map (ren ρ)) (ts.map fun e => (ren ρ e.1, e.2)) = LinAtom.linOf V ts
  | [] => rfl
  | (x, c) :: ts => by simp only [List.map_cons, LinAtom.linOf, idxIn_ren, linOf_ren V ts]

theorem toAtom_ren (V : List ID) (a : LinAtom) : (renA ρ a).toAtom (V.map (ren ρ)) = a.toAtom V := by
  simp only [LinAtom.toAtom, renA, linOf_ren]

theorem toAtoms_ren (A : AtomLog) : AtomLog.toAtoms (renL ρ A) = A.toAtoms := by
  simp only [AtomLog.toAtoms, cols_ren]
  simp only [renL, List.map_map, Function.comp_def, toAtom_ren]

theorem canonize_ren (D : DecisionMap) (A : AtomLog) : AtomLog.canonize (renM ρ D) (renL ρ A) = renL ρ (A.canonize D) := by
  simp only [AtomLog.canonize, renL, renA, LinAtom.rename, List.map_map, Function.comp_def, canon_ren]

theorem clog_ren (b : Branch) : (renB ρ b).clog = renL ρ b.clog := canonize_ren b.map b.log

theorem expand_ren (D : DecisionMap) (A : AtomLog) (m : List Int) : AtomLog.expand (renM ρ D) (renL ρ A) m = A.expand D m := by
  simp only [AtomLog.expand, AtomLog.colMap, canonize_ren, cols_ren, List.map_map, List.length_map, Function.comp_def, canon_ren,
    idxIn_ren]

/-! ## The label -/

/-- **What the leaf check gives the solver is the same list of atoms.** -/
theorem store_ren (S : TypingCtx) (b : Branch) : store (renS ρ S) (renB ρ b) = store S b := by
  simp only [store, clog_ren, cols_ren, toAtoms_ren]
  rw [show (renB ρ b).map = renM ρ b.map from rfl, exactStore_ren, Option.map_map]
  rfl

/-- **The label doesn't change**, point included, for every solver and credit, when branch and context are renamed together. -/
theorem leafLabel_ren (S : TypingCtx) (s : List Atom → Verdict) (f : Nat) (b : Branch) :
    leafLabel (renS ρ S) s f (renB ρ b) = leafLabel S s f b := by
  have empty : (renB ρ b).log.isEmpty = b.log.isEmpty := by cases h : b.log <;> simp [renB, renL, h]
  unfold leafLabel
  rw [empty, clog_ren, cols_ren, toAtoms_ren, show (renB ρ b).map = renM ρ b.map from rfl, exactStore_ren]
  split
  · rfl
  · cases exactStore S b.map b.clog.cols with
    | none => rfl
    | some E =>
      simp only [Option.map_some, show (renB ρ b).log = renL ρ b.log from rfl, expand_ren]

/-- For the solver of the default schedule. -/
theorem label_ren (S : TypingCtx) (r f : Nat) (b : Branch) : label (renS ρ S) r f (renB ρ b) = label S r f b :=
  leafLabel_ren S _ f b

/-- The sufficient credit is the same too. -/
theorem enough_ren (S : TypingCtx) (r : Nat) (b : Branch) : enough (renS ρ S) r (renB ρ b) = enough S r b := by
  unfold enough; rw [store_ren]

/-- The value that a point gives a name of the log. -/
def read (A : AtomLog) (m : List Int) (x : ID) : Int := envOf m (idxIn A.cols x)

/-- **A point is read by names**: what it says of `x` it says of the renamed `x` in the renamed log. -/
theorem read_ren (A : AtomLog) (m : List Int) (x : ID) : read (renL ρ A) m (ren ρ x) = read A m x := by
  simp only [read, cols_ren, idxIn_ren]

/-- **A visible name keeps its value.** -/
theorem read_visible (A : AtomLog) (m : List Int) {x : ID} (h : ρ.Fixes x.root) : read (renL ρ A) m x = read A m x := by
  have := read_ren (ρ := ρ) A m x
  rwa [ren_fixed h] at this

/-! ## The typing context -/

theorem context_store {S S' : TypingCtx} {D : DecisionMap} {V : List ID} {E E' : ExactStore} (h : exactStore S D V = some E)
    (h' : exactStore S' D V = some E') : E = E' := by
  unfold exactStore at h h'
  split at h
  · split at h'
    · cases h; cases h'; rfl
    · cases h'
  · cases h

/-- **Two contexts give one label, unless one of them doesn't allow the store.** Then that label is unresolved. -/
theorem label_context (S S' : TypingCtx) (s : List Atom → Verdict) (f : Nat) (b : Branch) :
    leafLabel S' s f b = leafLabel S s f b ∨ leafLabel S' s f b = some .unresolved ∨ leafLabel S s f b = some .unresolved := by
  unfold leafLabel
  split
  · exact .inl rfl
  · cases e : exactStore S b.map b.clog.cols with
    | none => exact .inr (.inr rfl)
    | some E =>
      cases e' : exactStore S' b.map b.clog.cols with
      | none => exact .inr (.inl rfl)
      | some E' => cases context_store e e'; exact .inl rfl

/-- **A context that is left behind** can only lose the label of the original branch, never give another. -/
theorem context_behind {S : TypingCtx} {s : List Atom → Verdict} {f : Nat} {b : Branch} :
    leafLabel S s f (renB ρ b) = leafLabel S s f b ∨ leafLabel S s f (renB ρ b) = some .unresolved ∨
      leafLabel S s f b = some .unresolved := by
  rw [← leafLabel_ren (ρ := ρ) S s f b]
  exact label_context _ _ s f _

/-- A column that isn't a number in the context stops the store. -/
theorem untyped_unresolved {S : TypingCtx} {s : List Atom → Verdict} {f : Nat} {b : Branch} (n : b.log ≠ []) {x : ID}
    (m : x ∈ b.clog.cols) (t : typeCodeOf S x ≠ some .nat) : leafLabel S s f b = some .unresolved := by
  have no : exactStore S b.map b.clog.cols = none := by
    unfold exactStore
    split
    · rename_i k
      simp only [exactOK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at k
      exact absurd (k.1.2 x (List.mem_append_left _ m)) t
    · rfl
  unfold leafLabel
  rw [List.isEmpty_eq_false_iff.mpr n, no]
  rfl

/-! ## Branches that agree only up to a renaming -/

section UpTo

variable {S : TypingCtx} {b c : Branch}

/-- A renamed valid branch is valid for the renamed context. -/
theorem valid_ren (v : b.Valid S) : (renB ρ b).Valid (renS ρ S) where
  ws := wellScoped_ren v.ws
  compat := by
    intro e m
    obtain ⟨⟨i, d⟩, m', rfl⟩ := List.mem_map.mp (show e ∈ b.map.map (renE ρ) from m)
    have := v.compat _ m'
    cases d with
    | «alias» j => simpa only [renE, renD, DecisionOK, AliasOK, typeCodeOf_ren] using this
    | ctor k a =>
      have site : IsBranch (renS ρ S) (ren ρ i) ↔ IsBranch S i := by
        cases i with
        | prog p => simp only [ren, IsBranch, renS, ρ.left]
        | arg _ _ => exact Iff.rfl
      simpa only [renE, renD, DecisionOK, CtorOK, typeCodeOf_ren, site] using this
  refs := by
    intro e m x h
    obtain ⟨e, m', rfl⟩ := List.mem_map.mp (show e ∈ b.log.map (fun e => (ren ρ e.1, renA ρ e.2)) from m)
    rw [refs_ren] at h
    obtain ⟨x, h', rfl⟩ := List.mem_map.mp h
    have := v.refs e m' x h'
    exact ⟨reach_ren this.1, (typeCodeOf_ren S x).trans this.2⟩
  keys := nodup_ren v.keys

/-- **Another map and log up to names, a later credit**: the settled point survives. -/
theorem upTo_found (h : SameUpTo ρ b c) (vb : b.Valid S) (vc : c.Valid (renS ρ S)) {r f f' : Nat}
    (k : enough (renS ρ S) r c ≤ f') (w : Witnessed S r f b) : Witnessed (renS ρ S) r f' c := by
  refine found_same h (valid_ren vb) vc (f := f) k ?_
  obtain ⟨m, w⟩ := w
  exact ⟨m, (label_ren S r f b).trans w⟩

/-- **And no credits make one dropped and the other witnessed.** -/
theorem upTo_opposed (h : SameUpTo ρ b c) (vb : b.Valid S) (vc : c.Valid (renS ρ S)) {r f f' : Nat} (d : label S r f b = none) :
    ¬ Witnessed (renS ρ S) r f' c :=
  never_opposed h (valid_ren vb) vc ((label_ren S r f b).trans d)

/-- **The point is carried over by names**: rename, then move it to the other log's columns. The checker accepts it there. -/
theorem upTo_replay (h : SameUpTo ρ b c) (vb : b.Valid S) (n : b.log ≠ []) {r f : Nat} {m : List Int}
    (w : label S r f b = some (.witnessed m)) : checkModel c.log.toAtoms (moved (renB ρ b) c m) = true :=
  replay_checked h (valid_ren vb) (fun e => n (List.map_eq_nil_iff.mp e)) ((label_ren S r f b).trans w)

/-- The renamed map, and the renamed atoms in any order. -/
def AtomsUpTo (ρ : Renaming) (b c : Branch) : Prop := SameAtoms (renB ρ b) c

/-- **Dropping agrees at every credit** when only the log's order differs after the renaming. No premise on the branches. -/
theorem atoms_dropped (h : AtomsUpTo ρ b c) (S : TypingCtx) (r f : Nat) :
    label S r f b = none ↔ label (renS ρ S) r f c = none := by
  rw [← label_ren (ρ := ρ)]; exact SameAtoms.dropped h _ r f

/-- **Being witnessed agrees only at a later credit.** -/
theorem atoms_found (h : AtomsUpTo ρ b c) {r f f' : Nat} (k : enough (renS ρ S) r c ≤ f') (w : Witnessed S r f b) :
    Witnessed (renS ρ S) r f' c := by
  refine SameAtoms.found h (f := f) k ?_
  obtain ⟨m, w⟩ := w
  exact ⟨m, (label_ren S r f b).trans w⟩

end UpTo

end Cleap.REP25
