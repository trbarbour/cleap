import KicsLean.AliasBranch
import Cleap.Bridge.REP19Solver
import Cleap.Bridge.REP10Branch

/-!
# Cleap.Bridge.REP19Label: which part of a leaf's label survives a change of the log's order (step REP19)

doc/TASK-LEAN-PARALLEL-501.md, "REP19". `label S r f b` is the label that the real leaf check gives a finished branch, with the
reference solver of radius `r` and the credit `f`: `none` (dropped), a point (witnessed) or unresolved. The columns of its store
follow the order of the log's references, so another order of the log is another order of columns.

* **Equal maps and the same atoms, in any order** (`SameAtoms`; no premise on keys or validity): both labels are dropped or
  neither is, at every credit (`SameAtoms.dropped`). A point found in one at *some* credit is found in the other at every credit
  from `enough` on (`SameAtoms.found`). Below that, one can be witnessed and the other unresolved (the tests).
* **The order of the columns is the whole reason**: if the column tables are equal, so are the labels (`label_rows`).
* **Branches that REP10 calls the same** (`SameBranch`, maps may differ): the settled point agrees (`found_same`), and no credits
  make one dropped and the other witnessed (`never_opposed`). But one may be dropped and the other unresolved for ever (the tests).
* **A point can be replayed** against the other branch, read by names (`moved`, `replay`).
-/

namespace Cleap.REP19

open KicsLean KicsLean.Linear KicsLean.DecisionMap
open Cleap.REP10

/-! ## The label and its store -/

/-- The label of a finished branch, with the solver of the default schedule. -/
def label (S : TypingCtx) (r f : Nat) (b : Branch) : Option BLabel := leafLabel S (refSolverC intervalCloser r) f b

/-- What the leaf check gives the solver. -/
def store (S : TypingCtx) (b : Branch) : Option (List Atom) := (exactStore S b.map b.clog.cols).map fun E => E.atoms ++ b.clog.toAtoms

theorem label_eq (S : TypingCtx) (r f : Nat) (b : Branch) : label S r f b =
    if b.log.isEmpty then some (.witnessed []) else match store S b with
      | none => some .unresolved
      | some Γ => if (solve (refSolverC intervalCloser r) f Γ).all Leaf.isClosed then none else match found r f Γ with
        | some m => some (.witnessed (b.log.expand b.map m))
        | none => some .unresolved := by
  unfold label leafLabel store
  split
  · rfl
  · cases exactStore S b.map b.clog.cols <;> rfl

/-- **When a label is dropped.** -/
theorem label_dropped {S : TypingCtx} {r f : Nat} {b : Branch} :
    label S r f b = none ↔ b.log ≠ [] ∧ ∃ Γ, store S b = some Γ ∧ 0 < f ∧ Crossing Γ := by
  rw [label_eq]
  cases b.log with
  | nil => simp
  | cons e A =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    cases store S b with
    | none => simp
    | some Γ =>
      simp only [Option.some.injEq, exists_eq_left', ← dropped_iff r f Γ]
      cases (solve (refSolverC intervalCloser r) f Γ).all Leaf.isClosed with
      | true => simp
      | false => cases found r f Γ <;> simp

/-- The branch has a point at this credit. -/
def Witnessed (S : TypingCtx) (r f : Nat) (b : Branch) : Prop := ∃ m, label S r f b = some (.witnessed m)

theorem open_of_inBox {r : Nat} {Γ : List Atom} (h : InBox r Γ) : ¬ Crossing Γ := fun x => by
  obtain ⟨ρ, m, _⟩ := h
  obtain ⟨c, e, _⟩ := crossing_closes x r
  exact checkClose_sound e ρ m

/-- **When a label is witnessed.** -/
theorem label_witnessed {S : TypingCtx} {r f : Nat} {b : Branch} :
    Witnessed S r f b ↔ b.log = [] ∨ ∃ Γ, store S b = some Γ ∧ ∃ m, found r f Γ = some m := by
  unfold Witnessed
  rw [label_eq]
  cases b.log with
  | nil => simp
  | cons e A =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, reduceCtorEq, false_or]
    cases store S b with
    | none => simp
    | some Γ =>
      simp only [Option.some.injEq, exists_eq_left']
      cases x : (solve (refSolverC intervalCloser r) f Γ).all Leaf.isClosed with
      | true =>
        simp only [ite_true, reduceCtorEq, exists_false, false_iff]
        rintro ⟨m, e⟩
        exact open_of_inBox (found_inBox e) ((dropped_iff r f Γ).mp x).2
      | false => cases found r f Γ <;> simp

/-- A credit that settles the label. -/
def enough (S : TypingCtx) (r : Nat) (b : Branch) : Nat := match store S b with
  | some Γ => refFuel r Γ
  | none => 0

/-- **From `enough` on, a label is witnessed exactly when the box of its store has a point.** -/
theorem label_settled {S : TypingCtx} {r f : Nat} {b : Branch} (h : enough S r b ≤ f) :
    Witnessed S r f b ↔ b.log = [] ∨ ∃ Γ, store S b = some Γ ∧ InBox r Γ := by
  rw [label_witnessed]
  unfold enough at h
  cases e : store S b with
  | none => simp
  | some Γ =>
    rw [e] at h
    simp only [Option.some.injEq, exists_eq_left', found_settled h]

theorem witnessed_inBox {S : TypingCtx} {r f : Nat} {b : Branch} (h : Witnessed S r f b) :
    b.log = [] ∨ ∃ Γ, store S b = some Γ ∧ InBox r Γ := by
  rcases label_witnessed.mp h with h | ⟨Γ, e, m, h⟩
  · exact .inl h
  · exact .inr ⟨Γ, e, found_inBox h⟩

/-! ## The order of rows -/

/-- **With one table of columns the labels are equal**, points included, at every credit. -/
theorem label_rows (S : TypingCtx) (r f : Nat) {D : DecisionMap} {A B : AtomLog} (h : A.Perm B) (raw : A.cols = B.cols)
    (can : (A.canonize D).cols = (B.canonize D).cols) : label S r f ⟨D, A⟩ = label S r f ⟨D, B⟩ := by
  have e : A.isEmpty = B.isEmpty := by
    cases A with
    | nil => rw [List.nil_perm.mp h]
    | cons a A => cases B with
      | nil => exact absurd (List.perm_nil.mp h) (by simp)
      | cons _ _ => rfl
  have x : ∀ m, A.expand D m = B.expand D m := fun m => by simp only [AtomLog.expand, AtomLog.colMap, raw, can]
  have p : (AtomLog.toAtoms (A.canonize D)).Perm (AtomLog.toAtoms (B.canonize D)) := by
    unfold AtomLog.toAtoms
    rw [can]
    exact (h.map _).map _
  unfold label leafLabel
  simp only [Branch.clog, e, x, can]
  split
  · rfl
  · cases exactStore S D (B.canonize D).cols with
    | none => rfl
    | some E =>
      have q := rows r f (p.append_left E.atoms)
      have closed : ∀ ls : List Leaf, ls.all Leaf.isClosed = (ls.map shape).all Prod.fst := fun ls => by
        rw [List.all_map]; rfl
      have first : ∀ ls : List Leaf, ls.findSome? Leaf.modelOf = (ls.map shape).findSome? Prod.snd := fun ls => by
        rw [List.findSome?_map]; rfl
      simp only [closed, first, q]

/-! ## The order of columns -/

/-- Equal maps, and the same atoms. Order, repetition and keys are free. -/
structure SameAtoms (b c : Branch) : Prop where
  maps : b.map = c.map
  atoms : ∀ a, a ∈ b.log.map Prod.snd ↔ a ∈ c.log.map Prod.snd

theorem SameAtoms.symm {b c : Branch} (h : SameAtoms b c) : SameAtoms c b := ⟨h.maps.symm, fun a => (h.atoms a).symm⟩

theorem SameAtoms.of_perm (D : DecisionMap) {A B : AtomLog} (h : A.Perm B) : SameAtoms ⟨D, A⟩ ⟨D, B⟩ :=
  ⟨rfl, fun _ => (h.map _).mem_iff⟩

/-- REP10's relation with equal maps gives it. -/
theorem SameAtoms.of_same {b c : Branch} (h : SameBranch b c) (e : b.map = c.map) : SameAtoms b c := by
  refine ⟨e, fun a => ⟨fun m => ?_, fun m => ?_⟩⟩ <;> obtain ⟨⟨g, a⟩, m', rfl⟩ := List.mem_map.mp m
  · exact List.mem_map.mpr ⟨_, mem_of_look ((h.look g).symm.trans (look_of_mem h.left m')), rfl⟩
  · exact List.mem_map.mpr ⟨_, mem_of_look ((h.look g).trans (look_of_mem h.right m')), rfl⟩

theorem mem_clog {b : Branch} {a : LinAtom} : (∃ g, (g, a) ∈ b.clog) ↔ ∃ x ∈ b.log.map Prod.snd, x.rename b.map.canon = a := by
  simp only [Branch.clog, AtomLog.canonize, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨g, e, m, _, h⟩; exact ⟨_, ⟨e, m, rfl⟩, h⟩
  · rintro ⟨_, ⟨e, m, rfl⟩, h⟩; exact ⟨e.1, e, m, rfl, h⟩

theorem SameAtoms.clog {b c : Branch} (h : SameAtoms b c) {a : LinAtom} (m : ∃ g, (g, a) ∈ b.clog) : ∃ g, (g, a) ∈ c.clog := by
  obtain ⟨x, m, e⟩ := mem_clog.mp m
  exact mem_clog.mpr ⟨x, (h.atoms x).mp m, h.maps ▸ e⟩

theorem mem_cols {A : AtomLog} {x : ID} : x ∈ A.cols ↔ ∃ a, (∃ g, (g, a) ∈ A) ∧ x ∈ a.refs := by
  simp only [AtomLog.cols, mem_nubID, AtomLog.refs, List.mem_flatMap]
  exact ⟨fun ⟨e, m, h⟩ => ⟨e.2, ⟨e.1, m⟩, h⟩, fun ⟨a, ⟨g, m⟩, h⟩ => ⟨(g, a), m, h⟩⟩

theorem SameAtoms.cols {b c : Branch} (h : SameAtoms b c) {x : ID} (m : x ∈ b.clog.cols) : x ∈ c.clog.cols := by
  obtain ⟨a, m, r⟩ := mem_cols.mp m
  exact mem_cols.mpr ⟨a, h.clog m, r⟩

theorem mem_dedup : ∀ {seen L : List ID} {u : ID}, u ∈ L → u ∉ seen → u ∈ dedupAux seen L
  | seen, v :: vs, u, m, n => by
    simp only [dedupAux]
    split
    · rename_i c
      rcases List.mem_cons.mp m with rfl | m
      · exact absurd (List.contains_iff_mem.mp c) n
      · exact mem_dedup m n
    · by_cases e : u = v
      · exact e ▸ List.mem_cons_self
      · refine List.mem_cons_of_mem _ (mem_dedup ((List.mem_cons.mp m).resolve_left e) fun x => ?_)
        exact (List.mem_cons.mp x).elim e n

theorem interned_sub {D : DecisionMap} {V W : List ID} (h : ∀ x ∈ V, x ∈ W) {u : ID} (m : u ∈ interned D V) : u ∈ interned D W := by
  by_cases w : u ∈ W
  · exact List.mem_append_left _ w
  · rcases List.mem_append.mp m with m | m
    · exact absurd (h _ m) w
    · obtain ⟨v, m, c⟩ := List.mem_flatMap.mp (mem_dedupAux m).1
      exact List.mem_append_right _ (mem_dedup (List.mem_flatMap.mpr ⟨v, h v m, c⟩) w)

theorem ok_sub {S : TypingCtx} {D : DecisionMap} {V W : List ID} (n : W.Nodup) (h : ∀ x, x ∈ V ↔ x ∈ W)
    (k : exactOK S D V = true) : exactOK S D W = true := by
  have sub : ∀ u, u ∈ interned D W → u ∈ interned D V := fun _ => interned_sub fun x => (h x).mpr
  simp only [exactOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at k ⊢
  refine ⟨⟨⟨n, fun v m => k.1.1.2 v ((h v).mpr m)⟩, fun u m => k.1.2 u (sub u m)⟩, fun u m => ?_⟩
  have e := k.2 u (sub u m)
  have back : ∀ j, (interned D V).contains j = true → (interned D W).contains j = true := fun j x =>
    List.contains_iff_mem.mpr (interned_sub (fun x => (h x).mp) (List.contains_iff_mem.mp x))
  unfold entryOK at e ⊢
  generalize lookupDec u D = o at e ⊢
  split at e <;> first | rfl | exact back _ e | cases e

theorem var_ren (f : Nat → Nat) (i : Nat) (ρ : Nat → Int) : (Lin.var (f i)).eval ρ = (Lin.var i).eval (ρ ∘ f) := by
  rw [Lin.eval_var, Lin.eval_var]; rfl

/-- The atoms of one name, over two tables that `f` relates. -/
theorem entry_ren {D : DecisionMap} {U W : List ID} {f : Nat → Nat} (h : ∀ u ∈ U, f (idxIn U u) = idxIn W u)
    (ok : U.all (entryOK D U) = true) {u : ID} (m : u ∈ U) : ∀ a ∈ entryAtoms D U u, ∃ b ∈ entryAtoms D W u, Carries f a b := by
  have k := List.all_eq_true.mp ok u m
  unfold entryOK at k
  unfold entryAtoms
  intro a x
  rcases List.mem_cons.mp x with rfl | x
  · refine ⟨_, List.mem_cons_self, ?_⟩
    intro ρ
    simp only [Lin.eval_sub, Lin.eval_const', ← h u m, var_ren]
  · split at k <;> rename_i q <;> simp only [q] at x ⊢
    · cases x
    · cases List.mem_singleton.mp x
      refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, fun ρ => ?_⟩
      simp only [Lin.eval_sub, ← h u m, ← h _ (List.contains_iff_mem.mp k), var_ren]
    · cases List.mem_singleton.mp x
      refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, fun ρ => ?_⟩
      simp only [← h u m, var_ren]
    · cases List.mem_singleton.mp x
      refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, fun ρ => ?_⟩
      simp only [Lin.eval_sub, Lin.eval_const', ← h u m, ← h _ (List.contains_iff_mem.mp k), var_ren]
    · cases k

theorem linOf_ren {V W : List ID} {f : Nat → Nat} (ρ : Nat → Int) : ∀ {ts : List (ID × Int)},
    (∀ t ∈ ts, f (idxIn V t.1) = idxIn W t.1) → (LinAtom.linOf W ts).eval ρ = (LinAtom.linOf V ts).eval (ρ ∘ f)
  | [], _ => rfl
  | (x, c) :: ts, h => by
    simp only [LinAtom.linOf, Lin.eval_add, Lin.eval_scale, linOf_ren ρ fun t m => h t (List.mem_cons_of_mem _ m),
      ← h _ List.mem_cons_self, var_ren]

theorem toAtom_ren {V W : List ID} {f : Nat → Nat} {a : LinAtom} (h : ∀ x ∈ a.refs, f (idxIn V x) = idxIn W x) :
    Carries f (a.toAtom V) (a.toAtom W) := by
  have k : ∀ ρ, (LinAtom.linOf W a.terms).eval ρ = (LinAtom.linOf V a.terms).eval (ρ ∘ f) := fun ρ =>
    linOf_ren ρ fun t m => h _ (List.mem_map_of_mem m)
  unfold LinAtom.toAtom
  cases a.rel <;> intro ρ <;> simp only [Lin.eval_add, Lin.eval_const', k ρ]

theorem idx_prefix {V R : List ID} {x : ID} : x ∈ V → idxIn (V ++ R) x = idxIn V x := by
  induction V with
  | nil => intro h; cases h
  | cons v vs ih =>
    intro h
    simp only [List.cons_append, idxIn]
    split
    · rfl
    · rename_i e
      rw [ih ((List.mem_cons.mp h).resolve_left fun x => e x.symm)]

/-- Every column of a store has its row `0 ≤ x`, so the width counts it. -/
theorem idx_width {S : TypingCtx} {b : Branch} {Γ : List Atom} (h : store S b = some Γ) {u : ID}
    (m : u ∈ interned b.map b.clog.cols) : idxIn (interned b.map b.clog.cols) u < storeWidth Γ := by
  obtain ⟨E, e, rfl⟩ := Option.map_eq_some_iff.mp h
  have mem : nonneg (idxIn (interned b.map b.clog.cols) u) ∈ E.atoms ++ b.clog.toAtoms := by
    refine List.mem_append_left _ ?_
    rw [(exactStore_spec e).2.2]
    exact List.mem_flatMap.mpr ⟨u, mem_nubID.mpr m, List.mem_cons_self⟩
  refine Nat.lt_of_lt_of_le ?_ (length_le_storeWidth mem)
  simp only [nonneg, Atom.lin, Lin.sub, Lin.add, Lin.scale, Lin.var, Lin.const', addC, List.length_map, List.length_append,
    List.length_replicate, List.length_cons, List.length_nil]
  omega

theorem var_length (i : Nat) : (Lin.var i).coeffs.length = i + 1 := by simp [Lin.var]
theorem sub_length {p q : Lin} {n : Nat} (h : p.coeffs.length ≤ n) (k : q.coeffs.length ≤ n) : (p.sub q).coeffs.length ≤ n := by
  unfold Lin.sub Lin.add Lin.scale
  exact LinAtom.length_addC_le h (by simpa using k)

/-- And there are no other columns. -/
theorem width_le {S : TypingCtx} {b : Branch} {Γ : List Atom} (h : store S b = some Γ) :
    storeWidth Γ ≤ (interned b.map b.clog.cols).length := by
  obtain ⟨E, e, rfl⟩ := Option.map_eq_some_iff.mp h
  have ⟨ok, _, at'⟩ := exactStore_spec e
  simp only [exactOK, Bool.and_eq_true] at ok
  have all : ∀ a ∈ E.atoms ++ b.clog.toAtoms, a.lin.coeffs.length ≤ (interned b.map b.clog.cols).length := by
    intro a m
    rcases List.mem_append.mp m with m | m
    · rw [at'] at m
      obtain ⟨u, mu, m⟩ := List.mem_flatMap.mp m
      have mu := mem_nubID.mp mu
      have v : ∀ {w}, w ∈ interned b.map b.clog.cols →
          (Lin.var (idxIn (interned b.map b.clog.cols) w)).coeffs.length ≤ (interned b.map b.clog.cols).length := fun x => by
        rw [var_length]; exact LinAtom.idxIn_lt x
      have k := List.all_eq_true.mp ok.2 u mu
      unfold entryOK at k
      unfold entryAtoms at m
      rcases List.mem_cons.mp m with rfl | m
      · exact sub_length (Nat.zero_le _) (v mu)
      · split at k <;> rename_i q <;> simp only [q] at m
        · cases m
        · cases List.mem_singleton.mp m; exact sub_length (v mu) (v (List.contains_iff_mem.mp k))
        · cases List.mem_singleton.mp m; exact v mu
        · cases List.mem_singleton.mp m; exact sub_length (sub_length (v mu) (v (List.contains_iff_mem.mp k))) (Nat.zero_le _)
        · cases k
    · refine Nat.le_trans (atomsWithin_iff.mp (AtomLog.atomsWithin _) a m) ?_
      simp only [interned, List.length_append]; omega
  generalize E.atoms ++ b.clog.toAtoms = Γ at all
  induction Γ with
  | nil => exact Nat.zero_le _
  | cons a Γ ih =>
    rw [storeWidth_cons]
    exact Nat.max_le.mpr ⟨all a List.mem_cons_self, ih fun x m => all x (List.mem_cons_of_mem _ m)⟩

/-- The stores of the two orders exist together, and each is the other with its columns renamed. -/
theorem SameAtoms.store {b c : Branch} (h : SameAtoms b c) {S : TypingCtx} {Γ : List Atom} (e : store S b = some Γ) :
    ∃ Δ, store S c = some Δ ∧ ∃ f, Renames f Γ Δ := by
  obtain ⟨E, x, rfl⟩ := Option.map_eq_some_iff.mp e
  have ⟨ok, _, rows⟩ := exactStore_spec x
  have same : ∀ x, x ∈ b.clog.cols ↔ x ∈ c.clog.cols := fun x => ⟨h.cols, h.symm.cols⟩
  have ok' : exactOK S c.map c.clog.cols = true := h.maps ▸ ok_sub (nodup_nubID _) same ok
  have x' : exactStore S c.map c.clog.cols =
      some ⟨interned c.map c.clog.cols, (nubID (interned c.map c.clog.cols)).flatMap (entryAtoms c.map (interned c.map c.clog.cols))⟩ :=
    ite_eq_left ok'
  have e' : REP19.store S c = some ((nubID (interned c.map c.clog.cols)).flatMap (entryAtoms c.map (interned c.map c.clog.cols)) ++
      c.clog.toAtoms) := by unfold REP19.store; rw [x']; rfl
  let φ : Nat → Nat := fun i => idxIn (interned c.map c.clog.cols) ((interned b.map b.clog.cols).getD i (.prog []))
  refine ⟨_, e', φ, ?_, ?_⟩
  · intro i w
    have w := Nat.lt_of_lt_of_le w (width_le e)
    refine idx_width e' (h.maps ▸ interned_sub (fun _ => h.cols) ?_)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem w]
    exact List.getElem_mem w
  · have f : ∀ u ∈ interned b.map b.clog.cols, φ (idxIn (interned b.map b.clog.cols) u) =
        idxIn (interned c.map c.clog.cols) u := by
      intro u m; dsimp only [φ]; rw [List.getD_eq_getElem?_getD, getElem?_idxIn m]; rfl
    intro a m
    rcases List.mem_append.mp m with m | m
    · rw [rows] at m
      obtain ⟨u, mu, m⟩ := List.mem_flatMap.mp m
      simp only [exactOK, Bool.and_eq_true] at ok
      obtain ⟨a', m', k⟩ := entry_ren (f := φ) f ok.2 (mem_nubID.mp mu) a m
      refine ⟨a', List.mem_append_left _ (List.mem_flatMap.mpr ⟨u, mem_nubID.mpr ?_, h.maps ▸ m'⟩), k⟩
      exact h.maps ▸ interned_sub (fun _ => h.cols) (mem_nubID.mp mu)
    · obtain ⟨⟨g, a⟩, m₀, rfl⟩ := List.mem_map.mp m
      obtain ⟨g', m'⟩ := h.clog ⟨g, m₀⟩
      refine ⟨_, List.mem_append_right _ (List.mem_map_of_mem m'), toAtom_ren fun x r => ?_⟩
      have p : x ∈ b.clog.cols := mem_cols.mpr ⟨a, ⟨g, m₀⟩, r⟩
      have := f x (List.mem_append_left _ p)
      rwa [show interned b.map b.clog.cols = b.clog.cols ++ _ from rfl, idx_prefix p,
        show interned c.map c.clog.cols = c.clog.cols ++ _ from rfl, idx_prefix (h.cols p)] at this

theorem SameAtoms.empty {b c : Branch} (h : SameAtoms b c) (e : b.log = []) : c.log = [] := by
  cases x : c.log with
  | nil => rfl
  | cons a A => have := (h.atoms a.2).mpr (by rw [x]; exact List.mem_cons_self); rw [e] at this; cases this

/-- **Dropping doesn't depend on the order**, at any credit. -/
theorem SameAtoms.dropped {b c : Branch} (h : SameAtoms b c) (S : TypingCtx) (r f : Nat) :
    label S r f b = none ↔ label S r f c = none := by
  have one : ∀ {b c : Branch}, SameAtoms b c → label S r f b = none → label S r f c = none := fun {b c} h x => by
    obtain ⟨n, Γ, e, p, x⟩ := label_dropped.mp x
    obtain ⟨Δ, e', _, q⟩ := h.store e
    exact label_dropped.mpr ⟨fun y => n (h.symm.empty y), Δ, e', p, q.crossing x⟩
  exact ⟨one h, one h.symm⟩

/-- **A point found in one order at any credit is found in the other from `enough` on.** So settled labels agree in kind. -/
theorem SameAtoms.found {b c : Branch} (h : SameAtoms b c) {S : TypingCtx} {r f f' : Nat} (k : enough S r c ≤ f')
    (w : Witnessed S r f b) : Witnessed S r f' c := by
  refine (label_settled k).mpr ?_
  rcases witnessed_inBox w with w | ⟨Γ, e, w⟩
  · exact .inl (h.empty w)
  · obtain ⟨Δ, e', _, _⟩ := h.store e
    obtain ⟨Γ', e'', _, q⟩ := h.symm.store e'
    cases e.symm.trans e''
    exact .inr ⟨Δ, e', q.inBox w⟩

/-! ## Maps that differ -/

/-- A chain only goes down. -/
theorem chain_le {σ : Valuation} {D : DecisionMap} (hσ : Coherent σ) (hD : σ ⊨ D) : ∀ (f : Nat) (u : ID) {n : Nat},
    N.L.decode (σ u) = some n → ∀ w ∈ chainF D f u, ∃ m, m ≤ n ∧ N.L.decode (σ w) = some m
  | 0, _, _, _, _, m => by simp [chainF] at m
  | f + 1, u, n, h, w, m => by
    simp only [chainF, List.mem_cons] at m
    rcases m with rfl | m
    · exact ⟨n, Nat.le_refl _, h⟩
    · split at m
      · rename_i j l
        have e := lookupDec_sound D hD l
        simp only [Decision.holds, decide_eq_true_eq] at e
        exact chain_le hσ hD f j (e ▸ h) w m
      · rename_i l
        have e := (holds_ctor_one σ hσ u 1 (σ (.arg 0 u))).mp ⟨lookupDec_sound D hD l, rfl⟩
        rw [e] at h
        simp only [N.L.decode] at h
        obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨m', le, d⟩ := chain_le hσ hD f (.arg 0 u) hy w m
        exact ⟨m', by omega, d⟩
      · simp at m

/-- A joint model in which every number that the log mentions is at most `r`. -/
def Small (r : Nat) (b : Branch) : Prop := ∃ σ, Coherent σ ∧ Joint σ b ∧
  ∀ e ∈ b.log, ∀ x ∈ e.2.refs, ∀ n, N.L.decode (σ x) = some n → n ≤ r

/-- **What the box means, without columns.** -/
theorem inBox_iff {S : TypingCtx} {b : Branch} (v : b.Valid S) {r : Nat} {Γ : List Atom} (h : store S b = some Γ) :
    InBox r Γ ↔ Small r b := by
  have hs := h
  obtain ⟨E, e, rfl⟩ := Option.map_eq_some_iff.mp h
  have reach := fun x hx y hy => (v.refs x hx y hy).1
  constructor
  · rintro ⟨ρ, m, k⟩
    obtain ⟨σ, hσ, hD, t, N, env⟩ := exactStoreA_complete v e m
    refine ⟨σ, hσ, ⟨hD, t⟩, fun a ma x mx n d => ?_⟩
    have c : b.map.canon x ∈ b.clog.cols :=
      AtomLog.canon_mem_cols _ _ (mem_nubID.mpr (List.mem_flatMap.mpr ⟨a, ma, mx⟩))
    have i := env _ (LinAtom.idxIn_lt c)
    rw [envAt_idxIn c, (canon_value v.ws hσ hD (reach a ma x mx)).2, d] at i
    have w := idx_width hs (u := b.map.canon x) (List.mem_append_left _ c)
    rw [show interned b.map b.clog.cols = b.clog.cols ++ _ from rfl, idx_prefix c] at w
    have := k _ w
    simp only [Option.getD_some] at i
    omega
  · rintro ⟨σ, hσ, ⟨hD, t⟩, small⟩
    have t' := (allTrue_canonize_iff v.ws reach hσ hD).mpr t
    obtain ⟨nat, M⟩ := AtomLog.true_iff.mp t'
    obtain ⟨mE, agree⟩ := exactStore_sound hσ hD nat e
    refine ⟨envAt σ E.cols, models_append.mpr ⟨mE, (models_congr (AtomLog.atomsWithin _) agree).mpr M⟩, fun i w => ?_⟩
    have w := Nat.lt_of_lt_of_le w (width_le hs)
    rw [(exactStore_spec e).2.1]
    have base : ∀ y ∈ b.clog.cols, ∃ n, n ≤ r ∧ N.L.decode (σ y) = some n := by
      intro y m
      obtain ⟨n, d⟩ := Option.isSome_iff_exists.mp (nat y m)
      refine ⟨n, ?_, d⟩
      obtain ⟨a, ⟨g, ma⟩, mr⟩ := mem_cols.mp m
      obtain ⟨⟨g', a'⟩, ma', q⟩ := List.mem_map.mp ma
      cases q
      rw [LinAtom.refs_rename] at mr
      obtain ⟨x, mx, rfl⟩ := List.mem_map.mp mr
      exact small _ ma' x mx n (by rw [← (canon_value v.ws hσ hD (reach _ ma' x mx)).2]; exact d)
    have all : ∀ y ∈ interned b.map b.clog.cols, ∃ n, n ≤ r ∧ N.L.decode (σ y) = some n := by
      intro y m
      rcases List.mem_append.mp m with m | m
      · exact base y m
      · obtain ⟨z, mz, c⟩ := List.mem_flatMap.mp (mem_dedupAux m).1
        obtain ⟨n, le, d⟩ := base z mz
        obtain ⟨n', le', d'⟩ := chain_le hσ hD _ z d y c
        exact ⟨n', Nat.le_trans le' le, d'⟩
    obtain ⟨n, le, d⟩ := all _ (List.getElem_mem w)
    simp only [envAt, nth_eq, List.getElem?_eq_getElem w, Option.bind_some, d, Option.getD_some]
    omega

section Same

variable {S : TypingCtx} {b c : Branch}

theorem small_same (h : SameBranch b c) {r : Nat} : Small r b → Small r c := fun ⟨σ, k, j, s⟩ =>
  ⟨σ, k, (h.joint.joint σ k).mp j, fun e m => s e (mem_of_look ((h.look _).trans (look_of_mem h.right m)))⟩

theorem empty_same (h : SameBranch b c) (e : b.log = []) : c.log = [] := by
  cases x : c.log with
  | nil => rfl
  | cons a A =>
    have := (h.look a.1).trans (look_of_mem h.right (by rw [x]; exact List.mem_cons_self))
    rw [e] at this; cases this

theorem store_valid (v : b.Valid S) : ∃ Γ, store S b = some Γ := by
  obtain ⟨E, e⟩ := exactStoreA_of_valid v
  exact ⟨_, Option.map_eq_some_iff.mpr ⟨E, e, rfl⟩⟩

/-- **The settled point survives a change of the map too.** -/
theorem found_same (h : SameBranch b c) (vb : b.Valid S) (vc : c.Valid S) {r f f' : Nat} (k : enough S r c ≤ f')
    (w : Witnessed S r f b) : Witnessed S r f' c := by
  refine (label_settled k).mpr ?_
  rcases witnessed_inBox w with w | ⟨Γ, e, w⟩
  · exact .inl (empty_same h w)
  · obtain ⟨Δ, e'⟩ := store_valid vc
    exact .inr ⟨Δ, e', (inBox_iff vc e').mpr (small_same h ((inBox_iff vb e).mp w))⟩

/-- **Never opposed**: whatever the two credits, one isn't dropped while the other has a point. -/
theorem never_opposed (h : SameBranch b c) (vb : b.Valid S) (vc : c.Valid S) {r f f' : Nat} (d : label S r f b = none) :
    ¬ Witnessed S r f' c := by
  intro w
  obtain ⟨n, Γ, e, _, x⟩ := label_dropped.mp d
  rcases witnessed_inBox w with w | ⟨Δ, e', w⟩
  · exact n (empty_same h.symm w)
  · exact open_of_inBox ((inBox_iff vb e).mpr (small_same h.symm ((inBox_iff vc e').mp w))) x

/-! ## Replaying a point -/

/-- A point over the columns of `b`'s log, read at the names of `c`'s. -/
def moved (b c : Branch) (m : List Int) : List Int := c.log.cols.map fun x => envOf m (idxIn b.log.cols x)

/-- **A point found for one branch is a point of the other**, once it is moved by names: one valuation satisfies the other map and
log and reads the moved point. -/
theorem replay (h : SameBranch b c) (vb : b.Valid S) (n : b.log ≠ []) {r f : Nat} {m : List Int}
    (w : label S r f b = some (.witnessed m)) :
    ∃ σ, Coherent σ ∧ Joint σ c ∧ NatAt σ c.log.cols ∧ ∀ k < c.log.cols.length, envAt σ c.log.cols k = envOf (moved b c m) k := by
  obtain ⟨Γ, e⟩ := store_valid vb
  obtain ⟨m₀, x, rfl⟩ : ∃ m₀, found r f Γ = some m₀ ∧ m = b.log.expand b.map m₀ := by
    rw [label_eq, e, List.isEmpty_eq_false_iff.mpr n] at w
    simp only [Bool.false_eq_true, ite_false] at w
    split at w
    · cases w
    · split at w
      · rename_i m₀ x; cases w; exact ⟨m₀, x, rfl⟩
      · cases w
  obtain ⟨E, y, rfl⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨σ, hσ, hD, t, N, env⟩ := exactStoreA_expand vb y (refSolverC_sound _ r f _ x)
  have sub : ∀ y ∈ c.log.cols, y ∈ b.log.cols := fun y m => by
    obtain ⟨a, ⟨g, m⟩, q⟩ := mem_cols.mp m
    exact mem_cols.mpr ⟨a, ⟨g, mem_of_look ((h.look g).trans (look_of_mem h.right m))⟩, q⟩
  refine ⟨σ, hσ, (h.joint.joint σ hσ).mp ⟨hD, t⟩, fun y m => N y (sub y m), fun k lt => ?_⟩
  have m := sub _ (List.getElem_mem lt)
  have := env _ (LinAtom.idxIn_lt m)
  rw [envAt_idxIn m] at this
  simp only [envAt, nth_eq, List.getElem?_eq_getElem lt, Option.bind_some, this, moved, envOf, nthD_eq, List.getD_eq_getElem?_getD,
    List.getElem?_map, Option.map_some, Option.getD_some]

/-- And the checker accepts it for the other log as it was written. -/
theorem replay_checked (h : SameBranch b c) (vb : b.Valid S) (n : b.log ≠ []) {r f : Nat} {m : List Int}
    (w : label S r f b = some (.witnessed m)) : checkModel c.log.toAtoms (moved b c m) = true := by
  obtain ⟨σ, _, j, _, env⟩ := replay h vb n w
  exact checkModel_iff.mpr ((models_congr (AtomLog.atomsWithin _) env).mp (AtomLog.true_iff.mp j.2).2)

end Same

end Cleap.REP19
