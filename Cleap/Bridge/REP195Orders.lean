import Cleap.Bridge.REP191Pair

/-!
# Cleap.Bridge.REP195Orders: one order of each absent list for all faces (step REP195)

doc/TASK-LEAN-AFTER-1570.md (#1635), "REP195"; results in doc/reports/REPORT-REP195.md. A table for seven fields lacks four
lists. A field that just two of them lack has a face, which is a table for six fields. A `Rule` says which two lists such a table
can lack. The rules are premises here.

* `support`: which fields a list has, read from the pattern. `orders`: the lists with these fields.
* `edges`: the pairs of lists with a rule. Fields without a rule are free.
* **`Fits`**: one order for each list, such that each pair obeys its rule. **`necessary`**: a table has such orders.
* **`fits`**, **`fits_iff`**: a search that finds out. So a pattern that it refuses has no table, if the rules hold.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Orders

open Absent (Word pos pos_inj pos_list)
open Rest hiding common
open Rest.Lists Two

/-- With `a` and `b` fields and `c` in common, the second list is one of `seconds`, in the names that the first one gives. -/
structure Rule where
  a : Nat
  b : Nat
  c : Nat
  seconds : List Word

/-- **What a rule says**, for tables of any six fields. -/
def Rule.Holds (r : Rule) : Prop := Only r.a r.b r.c r.seconds

/-! ## Reading a pattern -/

/-- The fields that list `i` has, by their places in the pattern. -/
def support (ms : List (List Bool)) (i : Nat) : Word := (List.range ms.length).filter fun f => (ms.getD f []).getD i false

/-- The lists with just these fields, each once. -/
def orders (s : Word) : List Word := (seqs s s.length).filter fun w => Nat.beq w.length s.length

/-- The rule for two lists with these fields. -/
def rule (T : List Rule) (p q : Word) : Option Rule :=
  T.find? fun r => Nat.beq r.a p.length && (Nat.beq r.b q.length && Nat.beq r.c (common p q))

/-- Two lists, the shorter one first, and what the second can be. -/
structure Edge where
  i : Nat
  j : Nat
  seconds : List Word

/-- What a field demands: something only if just two lists lack it, and there is a rule for them. -/
def edge (T : List Rule) (ms : List (List Bool)) (m : List Bool) : Option Edge := match miss m [0, 1, 2, 3] with
  | [i, j] => bif Nat.ble (support ms i).length (support ms j).length then
      (rule T (support ms i) (support ms j)).map fun r => ⟨i, j, r.seconds⟩
    else (rule T (support ms j) (support ms i)).map fun r => ⟨j, i, r.seconds⟩
  | _ => none

def edges (T : List Rule) (ms : List (List Bool)) : List Edge := ms.filterMap (edge T ms)

/-- **These orders of the lists fit**, the same for all fields: each pair of lists with a rule obeys it. -/
def Obeys (T : List Rule) (ms : List (List Bool)) (w : Nat → Word) : Prop :=
  (∀ i, w i ∈ orders (support ms i)) ∧ ∀ e ∈ edges T ms, label (w e.i) (w e.j) ∈ e.seconds

/-- **One order for each list**, such that they fit. -/
def Fits (T : List Rule) (ms : List (List Bool)) : Prop := ∃ w, Obeys T ms w

/-- **No pair of lists is impossible by itself.** -/
def possible (T : List Rule) (ms : List (List Bool)) : Bool := (edges T ms).all fun e => !e.seconds.isEmpty

theorem Fits.possible {T : List Rule} {ms : List (List Bool)} (h : Fits T ms) : possible T ms = true := by
  obtain ⟨w, _, h⟩ := h
  refine List.all_eq_true.mpr fun e he => ?_
  have := h e he
  cases s : e.seconds with
  | nil => rw [s] at this; cases this
  | cons => rfl

/-! ## A table has such orders -/

theorem mem_orders {s w : Word} (hw : w.Nodup) (hs : s.Nodup) (h : ∀ f, f ∈ w ↔ f ∈ s) : w ∈ orders s :=
  have l : w.length = s.length := (Extra.same_perm hs hw h).length_eq
  List.mem_filter.mpr ⟨mem_seqs_of hw (fun f hf => (h f).mp hf) (Nat.le_of_eq l), Nat.beq_eq.mpr l⟩

theorem support_nodup (ms : List (List Bool)) (i : Nat) : (support ms i).Nodup :=
  (Absent.range_nodup ms.length).sublist List.filter_sublist

theorem rule_spec {T : List Rule} {p q : Word} {r : Rule} (h : rule T p q = some r) :
    r ∈ T ∧ r.a = p.length ∧ r.b = q.length ∧ r.c = common p q := by
  unfold rule at h
  have e := List.find?_some h
  obtain ⟨a, e⟩ := Bool.and_eq_true_iff.mp e
  obtain ⟨b, c⟩ := Bool.and_eq_true_iff.mp e
  exact ⟨List.mem_of_find?_eq_some h, Nat.eq_of_beq_eq_true a, Nat.eq_of_beq_eq_true b, Nat.eq_of_beq_eq_true c⟩

section
variable {α : Type} [DecidableEq α] {ws rs : List (List α)} {xs ys : List α}

theorem pos_get (hy : ys.Nodup) {f : Nat} (h : f < ys.length) : pos ys[f] ys = f := by
  have e := (List.map_congr_left fun x _ => (Nat.zero_add _).symm).trans (pos_list hy)
  have := congrArg (·[f]?) e
  simpa only [List.getElem?_map, List.getElem?_eq_getElem h, Option.map_some, List.getElem?_range' h, Nat.zero_add,
    Nat.one_mul, Option.some.injEq] using this

theorem mask_bit (rs : List (List α)) (x : α) (i : Nat) : (mask rs x).getD i false = decide (x ∈ rs.getD i []) := by
  unfold mask
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases rs[i]? <;> rfl

theorem at_place (rs : List (List α)) {f : Nat} (h : f < ys.length) : (ys.map (mask rs)).getD f [] = mask rs ys[f] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]; rfl

/-- The fields of a list, by their places. -/
theorem mem_support {i f : Nat} : f ∈ support (pattern ys rs) i ↔ ∃ h : f < ys.length, ys[f] ∈ rs.getD i [] := by
  unfold support pattern
  rw [List.mem_filter, List.mem_range, List.length_map]
  constructor
  · intro ⟨h, b⟩
    rw [at_place rs h] at b
    refine ⟨h, ?_⟩
    exact of_decide_eq_true ((mask_bit rs ys[f] i).symm.trans b)
  · intro ⟨h, m⟩
    refine ⟨h, ?_⟩
    rw [at_place rs h]
    exact (mask_bit rs ys[f] i).trans (decide_eq_true m)

theorem common_perm {p p' q q' : Word} (hp : ∀ x, x ∈ p ↔ x ∈ p') (hq : q.Perm q') : common p q = common p' q' :=
  ((hq.filter _).length_eq).trans (congrArg _ (List.filter_congr fun x _ => decide_eq_decide.mpr (hp x)))

/-- **The four lists of a table for seven fields fit**, in the names that the pattern gives. All rules are used for tables of six
fields. -/
theorem own_orders {T : List Rule} (known : ∀ r ∈ T, r.Holds) (E : Extras ws xs rs) (hx : xs.Nodup) (h₇ : xs.length = 7)
    (h₄ : rs.length = 4) (ne : ∀ r ∈ rs, r ≠ []) (hy : ys.Perm xs) :
    Obeys T (pattern ys rs) fun i => (rs.getD i []).map (pos · ys) := by
  have ny : ys.Nodup := hy.nodup_iff.mpr hx
  have hr (i : Nat) : (rs.getD i []).Nodup ∧ ∀ x ∈ rs.getD i [], x ∈ xs := by
    rw [List.getD_eq_getElem?_getD]
    cases e : rs[i]? with
    | none => exact ⟨.nil, nofun⟩
    | some r => exact E.clean r (List.mem_of_getElem? e)
  have inj : ∀ x ∈ xs, ∀ y ∈ xs, pos x ys = pos y ys → x = y := fun x hx y hy' e =>
    pos_inj (hy.mem_iff.mpr hx) (hy.mem_iff.mpr hy') e
  have nw (i : Nat) : ((rs.getD i []).map (pos · ys)).Nodup :=
    List.pairwise_map.mpr ((hr i).1.imp_of_mem fun ha hb n e => n (inj _ ((hr i).2 _ ha) _ ((hr i).2 _ hb) e))
  have mw (i f : Nat) : f ∈ (rs.getD i []).map (pos · ys) ↔ f ∈ support (pattern ys rs) i := by
    rw [mem_support, List.mem_map]
    constructor
    · intro ⟨x, m, e⟩
      obtain ⟨g, l, rfl⟩ := List.getElem_of_mem (hy.mem_iff.mpr ((hr i).2 x m))
      rw [pos_get ny l] at e
      subst e
      exact ⟨l, m⟩
    · exact fun ⟨l, m⟩ => ⟨_, m, pos_get ny l⟩
  have perm (i : Nat) : (support (pattern ys rs) i).Perm ((rs.getD i []).map (pos · ys)) :=
    Extra.same_perm (nw i) (support_nodup ..) fun f => (mw i f).symm
  -- a rule, at the face of a field that lists `i` and `j` lack
  have use {x : α} (hx' : x ∈ xs) {i j : Nat} (h : left x rs = [rs.getD i [], rs.getD j []] ∨ left x rs = [rs.getD j [], rs.getD i []])
      {r : Rule} (ru : rule T (support (pattern ys rs) i) (support (pattern ys rs) j) = some r) :
      label ((rs.getD i []).map (pos · ys)) ((rs.getD j []).map (pos · ys)) ∈ r.seconds := by
    obtain ⟨mr, ea, eb, ec⟩ := rule_spec ru
    have S : Lacks (keep (without x xs) ws) [rs.getD i [], rs.getD j []] (without x xs) :=
      h.elim (face E hx ne) fun h => (face E hx ne h).swap
    have mem {k : Nat} (h : rs.getD k [] ∈ left x rs) : ∀ y ∈ rs.getD k [], y ∈ without x xs := fun y hy =>
      mem_without.mpr ⟨(hr k).2 y hy, fun e => (mem_left.mp h).2 (e ▸ hy)⟩
    have mi : rs.getD i [] ∈ left x rs := h.elim (fun h => h ▸ .head _) fun h => h ▸ .tail _ (.head _)
    have mj : rs.getD j [] ∈ left x rs := h.elim (fun h => h ▸ .tail _ (.head _)) fun h => h ▸ .head _
    have k := known r mr α _ _ _ _ (hx.sublist List.filter_sublist) (Nat.succ.inj ((without_length hx hx').trans h₇)) (hr i).1
      (hr j).1 (mem mi) (mem mj) S
      ((ea.trans ((perm i).length_eq.trans (List.length_map _))).symm)
      ((eb.trans ((perm j).length_eq.trans (List.length_map _))).symm)
      ((ec.trans ((common_perm (fun f => (mw i f).symm) (perm j)).trans (common_map inj (hr i).2 (hr j).2))).symm)
    rwa [label_map inj (hr i).2 (hr j).2]
  refine ⟨fun i => mem_orders (nw i) (support_nodup ..) (mw i), fun e he => ?_⟩
  obtain ⟨m, hm, he⟩ := List.mem_filterMap.mp he
  obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hm
  have hx' := hy.mem_iff.mp hx'
  have all : [0, 1, 2, 3].map (fun i => rs.getD i []) = rs := match rs, h₄ with
    | [_, _, _, _], _ => rfl
  have l : left x rs = (miss (mask rs x) [0, 1, 2, 3]).map fun i => rs.getD i [] := by
    rw [← miss_map, all, miss_mask]
  unfold edge at he
  split at he
  next i j c =>
    rw [c] at l
    cases b : Nat.ble (support (pattern ys rs) i).length (support (pattern ys rs) j).length with
    | true =>
      rw [b] at he
      obtain ⟨r, ru, rfl⟩ := Option.map_eq_some_iff.mp he
      exact use hx' (.inl l) ru
    | false =>
      rw [b] at he
      obtain ⟨r, ru, rfl⟩ := Option.map_eq_some_iff.mp he
      exact use hx' (.inr l) ru
  next => cases he

/-- **A table for seven fields gives orders that fit.** -/
theorem necessary {T : List Rule} (known : ∀ r ∈ T, r.Holds) (E : Extras ws xs rs) (hx : xs.Nodup) (h₇ : xs.length = 7)
    (h₄ : rs.length = 4) (ne : ∀ r ∈ rs, r ≠ []) (hy : ys.Perm xs) : Fits T (pattern ys rs) :=
  ⟨_, own_orders known E hx h₇ h₄ ne hy⟩

end

/-! ## The search -/

/-- Whether two lists obey their rule, as far as both are known. -/
def obeys (known : List (Nat × Word)) (e : Edge) : Bool := match known.lookup e.i, known.lookup e.j with
  | some p, some q => e.seconds.any (Absent.same (label p q))
  | _, _ => true

/-- One of the orders for each list, one list after the other. -/
def solve (es : List Edge) : List (Nat × List Word) → List (Nat × Word) → Bool
  | [], known => es.all (obeys known)
  | (i, os) :: is, known => os.any fun w => es.all (obeys ((i, w) :: known)) && solve es is ((i, w) :: known)

/-- The lists with a rule, the shortest first. -/
def lists (ms : List (List Bool)) (es : List Edge) : List Nat := (List.range (ms.length + 1)).flatMap fun n =>
  [0, 1, 2, 3].filter fun i => Nat.beq (support ms i).length n && es.any fun e => Nat.beq e.i i || Nat.beq e.j i

/-- **Whether there are orders that fit.** -/
def fits (T : List Rule) (ms : List (List Bool)) : Bool :=
  (fun es => es.all (fun e => !e.seconds.isEmpty) && solve es ((lists ms es).map fun i => (i, orders (support ms i))) []) (edges T ms)

variable {ms : List (List Bool)} {es : List Edge}

theorem obeys_iff {known : List (Nat × Word)} {e : Edge} :
    obeys known e = true ↔ ∀ p q, known.lookup e.i = some p → known.lookup e.j = some q → label p q ∈ e.seconds := by
  unfold obeys
  split
  next p q hp hq =>
    refine ⟨fun h p' q' hp' hq' => ?_, fun h => List.any_eq_true.mpr ⟨_, h p q hp hq, Absent.same_iff.mpr rfl⟩⟩
    obtain ⟨u, hu, s⟩ := List.any_eq_true.mp h
    cases hp.symm.trans hp'; cases hq.symm.trans hq'
    exact Absent.same_iff.mp s ▸ hu
  next no => exact ⟨fun _ p q hp hq => (no p q hp hq).elim, fun _ => rfl⟩

theorem solve_of {w : Nat → Word} (hw : ∀ i, w i ∈ orders (support ms i)) (he : ∀ e ∈ es, label (w e.i) (w e.j) ∈ e.seconds) :
    ∀ (is : List Nat) (known : List (Nat × Word)), (∀ i p, known.lookup i = some p → p = w i) →
      solve es (is.map fun i => (i, orders (support ms i))) known = true := by
  have ok {known : List (Nat × Word)} (h : ∀ i p, known.lookup i = some p → p = w i) : es.all (obeys known) = true :=
    List.all_eq_true.mpr fun e m => obeys_iff.mpr fun p q hp hq => h _ _ hp ▸ h _ _ hq ▸ he e m
  intro is
  induction is with
  | nil => exact fun _ h => ok h
  | cons i is ih =>
    intro known h
    have h' : ∀ j p, ((i, w i) :: known).lookup j = some p → p = w j := fun j p e => by
      rw [List.lookup_cons] at e
      cases b : j == i with
      | true => rw [b] at e; rw [show j = i from of_decide_eq_true b]; exact (Option.some.inj e).symm
      | false => rw [b] at e; exact h j p e
    exact List.any_eq_true.mpr ⟨w i, hw i, Bool.and_eq_true_iff.mpr ⟨ok h', ih _ h'⟩⟩

theorem of_solve : ∀ (is : List Nat) (known : List (Nat × Word)), (∀ i p, known.lookup i = some p → p ∈ orders (support ms i)) →
    solve es (is.map fun i => (i, orders (support ms i))) known = true → ∃ all : List (Nat × Word),
      (∀ i p, all.lookup i = some p → p ∈ orders (support ms i)) ∧
      (∀ i, i ∈ is ∨ (known.lookup i).isSome → (all.lookup i).isSome) ∧ ∀ e ∈ es, obeys all e = true
  | [], known, h, s => ⟨known, h, fun _ h => h.resolve_left nofun, List.all_eq_true.mp s⟩
  | i :: is, known, h, s => by
    obtain ⟨w, hw, s⟩ := List.any_eq_true.mp s
    obtain ⟨all, a, b, c⟩ := of_solve is ((i, w) :: known) (fun j p e => by
      rw [List.lookup_cons] at e
      cases b : j == i with
      | true => rw [b] at e; rw [show j = i from of_decide_eq_true b]; exact Option.some.inj e ▸ hw
      | false => rw [b] at e; exact h j p e) (Bool.and_eq_true_iff.mp s).2
    refine ⟨all, a, fun j hj => b j ?_, c⟩
    rw [List.lookup_cons]
    cases b : j == i with
    | true => exact .inr rfl
    | false => exact hj.imp (fun h => (List.mem_cons.mp h).resolve_left fun e =>
      Bool.false_ne_true (b.symm.trans (decide_eq_true e))) id

theorem mem_miss {γ : Type} : ∀ {m : List Bool} {as : List γ} {a : γ}, a ∈ miss m as → a ∈ as
  | false :: _, _ :: _, _, h => (List.mem_cons.mp h).elim (fun e => e ▸ .head _) fun h => .tail _ (mem_miss h)
  | true :: _, _ :: _, _, h => .tail _ (mem_miss h)
  | [], [], _, h => h
  | [], _ :: _, _, h => nomatch h
  | false :: _, [], _, h => nomatch h
  | true :: _, [], _, h => nomatch h

theorem edge_there {T : List Rule} {m : List Bool} {e : Edge} (h : edge T ms m = some e) :
    e.i ∈ [0, 1, 2, 3] ∧ e.j ∈ [0, 1, 2, 3] := by
  unfold edge at h
  split at h
  next i j c =>
    have a : i ∈ [0, 1, 2, 3] := mem_miss (m := m) (c ▸ .head _)
    have b : j ∈ [0, 1, 2, 3] := mem_miss (m := m) (c ▸ .tail _ (.head _))
    revert h
    cases Nat.ble (support ms i).length (support ms j).length <;> intro h <;>
      (obtain ⟨r, _, rfl⟩ := Option.map_eq_some_iff.mp h)
    · exact ⟨b, a⟩
    · exact ⟨a, b⟩
  next => cases h

/-- **The search is exact.** -/
theorem fits_iff {T : List Rule} : fits T ms = true ↔ Fits T ms := by
  refine ⟨fun h => ?_, fun h => Bool.and_eq_true_iff.mpr ⟨h.possible, ?_⟩⟩
  · obtain ⟨all, a, b, c⟩ := of_solve _ [] nofun (Bool.and_eq_true_iff.mp h).2
    refine ⟨fun i => (all.lookup i).getD (support ms i), fun i => ?_, fun e he => ?_⟩
    · show (all.lookup i).getD _ ∈ _
      cases e : all.lookup i with
      | none => exact mem_orders (support_nodup ..) (support_nodup ..) fun _ => .rfl
      | some p => exact a i p e
    · obtain ⟨m, _, hm⟩ := List.mem_filterMap.mp he
      obtain ⟨hi, hj⟩ := edge_there hm
      have there {i : Nat} (hi : i ∈ [0, 1, 2, 3]) (u : (Nat.beq e.i i || Nat.beq e.j i) = true) : (all.lookup i).isSome :=
        b i (.inl (List.mem_flatMap.mpr ⟨(support ms i).length,
          List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range))),
          List.mem_filter.mpr ⟨hi, Bool.and_eq_true_iff.mpr ⟨Nat.beq_refl _, List.any_eq_true.mpr ⟨e, he, u⟩⟩⟩⟩))
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (there hi (by rw [Nat.beq_refl]; rfl))
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (there hj (by rw [Nat.beq_refl, Bool.or_true]))
      show label ((all.lookup e.i).getD _) ((all.lookup e.j).getD _) ∈ _
      rw [hp, hq]
      exact obeys_iff.mp (c e he) p q hp hq
  · obtain ⟨w, hw, h⟩ := h
    exact solve_of hw h _ [] nofun

end Cleap.Trace.Obs.FieldsEnv.Orders
