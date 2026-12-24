/-!
# Cleap.Bridge.REP4Store: when may a store change its representation? (step REP4)

doc/TASK-REP4.md; doc/NOTE-REPRESENTATION.md, "A redundant representation". A model of its own: it imports nothing, and
nothing of the runtime reads it. `Cleap/Tests/REP4Map.lean` says what carries over to the search's decision map.

* `Store`, `Lawful`: a type of states with `empty`, `lookup` and `update`, and the three laws about lookup.
* `Client`, `run`: finite clients. **A legal continuation is any total function from the answer of a lookup to the rest
  of the client.** The type of clients names no state, so a client can't look at a representation.
* `Agree`: two states answer every lookup alike. `run_agree`: from states that agree, a client returns the same value,
  makes the same reads in the same order, and ends in states that agree.
* **What enters the simulation** is `Closed`, that corresponding updates keep agreement, and nothing else. `closed_iff`:
  it is also necessary. The laws `same` and `others` give it (`Lawful.closed`), and `empties` is used for the
  start only (`run_empty`).
* `lists` (the first match counts), `tables` (a function), `tidy` (a list from which an update deletes the old
  bindings of its key). None needs a list of all keys.
* `replay_unique`: a conversion from lists that keeps `empty` and `update` is determined, up to agreement.
* `Enumeration`, `expand`, `normal`: **a list of all keys enters here, and not before.** That the list is complete gives
  the round trips. That it has no duplicates gives `normal_distinct` and `normal_fixes` only.
* `perm_of_agree`: without shadowed bindings, agreement determines a list up to its order. So the enumeration
  is needed to fix an order, not to remove shadows.
-/

namespace Cleap.REP4

/-! ## The interface -/

/-- A store: its states, and the three operations. -/
structure Store (K V : Type) where
  State : Type
  empty : State
  lookup : State → K → Option V
  update : K → V → State → State

/-- The laws, which say what lookup answers after each operation. -/
structure Lawful {K V : Type} (S : Store K V) : Prop where
  empties : ∀ k, S.lookup S.empty k = none
  same : ∀ k v s, S.lookup (S.update k v s) k = some v
  others : ∀ k v s j, j ≠ k → S.lookup (S.update k v s) j = S.lookup s j

/-- The relation between states: every lookup has the same answer. -/
def Agree {K V : Type} (S T : Store K V) (s : S.State) (t : T.State) : Prop :=
  ∀ k, S.lookup s k = T.lookup t k

/-- Corresponding updates keep agreement. -/
def Closed {K V : Type} (S T : Store K V) : Prop :=
  ∀ k v s t, Agree S T s t → Agree S T (S.update k v s) (T.update k v t)

/-! ## Clients -/

/-- A finite client: return a value, look a key up and go on by the answer, or write and go on. -/
inductive Client (K V A : Type) where
  | done (a : A)
  | ask (k : K) (next : Option V → Client K V A)
  | put (k : K) (v : V) (next : Client K V A)

/-- What a run gives: the value, the reads in order with their answers, and the last state. -/
structure Outcome (State K V A : Type) where
  value : A
  reads : List (K × Option V)
  final : State

/-- Run a client on the states of a store. -/
def run {K V A : Type} (S : Store K V) : Client K V A → S.State → Outcome S.State K V A
  | .done a, s => ⟨a, [], s⟩
  | .ask k next, s =>
    let r := run S (next (S.lookup s k)) s
    ⟨r.value, (k, S.lookup s k) :: r.reads, r.final⟩
  | .put k v next, s => run S next (S.update k v s)

/-- Two runs that no client can tell apart, now or later. -/
structure SameRun {K V A : Type} (S T : Store K V) (r : Outcome S.State K V A) (r' : Outcome T.State K V A) :
    Prop where
  value : r.value = r'.value
  reads : r.reads = r'.reads
  final : Agree S T r.final r'.final

section Simulation

variable {K V A : Type} {S T U : Store K V}

theorem Agree.symm {s : S.State} {t : T.State} (h : Agree S T s t) : Agree T S t s := fun k => (h k).symm
theorem Agree.trans {s : S.State} {t : T.State} {u : U.State} (h : Agree S T s t) (h' : Agree T U t u) :
    Agree S U s u := fun k => (h k).trans (h' k)

/-- **The client theorem.** No law is a premise, and equality of keys needn't be decidable. -/
theorem run_agree (h : Closed S T) : ∀ (c : Client K V A) (s : S.State) (t : T.State), Agree S T s t →
    SameRun S T (run S c s) (run T c t)
  | .done _, _, _, a => ⟨rfl, rfl, a⟩
  | .ask k next, s, t, a => by
    have ih := run_agree h (next (T.lookup t k)) s t a
    simp only [run, a k]
    exact ⟨ih.value, congrArg _ ih.reads, ih.final⟩
  | .put k v next, s, t, a => run_agree h next _ _ (h k v s t a)

/-- The laws `same` and `others` of both stores keep agreement. Keys are compared here. -/
theorem Lawful.closed [DecidableEq K] (hS : Lawful S) (hT : Lawful T) : Closed S T := fun k v s t a j =>
  if e : j = k then by subst e; exact (hS.same j v s).trans (hT.same j v t).symm
  else (hS.others k v s j e).trans ((a j).trans (hT.others k v t j e).symm)

/-- The law `empties` is used for the start, and only there. -/
theorem Lawful.agree_empty (hS : Lawful S) (hT : Lawful T) : Agree S T S.empty T.empty := fun k =>
  (hS.empties k).trans (hT.empties k).symm

theorem run_empty [DecidableEq K] (hS : Lawful S) (hT : Lawful T) (c : Client K V A) :
    SameRun S T (run S c S.empty) (run T c T.empty) := run_agree (hS.closed hT) c _ _ (hS.agree_empty hT)

/-- **The converse**: one lookup at every key determines agreement. -/
theorem agree_of_lookups {s : S.State} {t : T.State}
    (h : ∀ k, (run S (.ask k .done) s).value = (run T (.ask k .done) t).value) : Agree S T s t := h

/-- **Agreement is what clients see**, when updates keep it. -/
theorem agree_iff (h : Closed S T) (s : S.State) (t : T.State) :
    Agree S T s t ↔ ∀ c : Client K V (Option V), (run S c s).value = (run T c t).value :=
  ⟨fun a c => (run_agree h c s t a).value, fun e => agree_of_lookups fun _ => e _⟩

/-- **The premise can't be weakened**: if clients can't tell states apart that agree, updates keep agreement. -/
theorem closed_iff : Closed S T ↔ ∀ s t, Agree S T s t →
    ∀ c : Client K V (Option V), (run S c s).value = (run T c t).value :=
  ⟨fun h s t a c => (run_agree h c s t a).value, fun h k v s t a j => h s t a (.put k v (.ask j .done))⟩

end Simulation

/-! ## Three stores that need no list of all keys -/

section Stores

variable {K V : Type} [DecidableEq K]

/-- The first binding of a key counts. -/
def find (s : List (K × V)) (k : K) : Option V :=
  match s with
  | [] => none
  | (j, v) :: s => if k = j then some v else find s k

theorem find_here (k : K) (v : V) (s : List (K × V)) : find ((k, v) :: s) k = some v := ite_eq_left rfl
theorem find_there {j k : K} (h : j ≠ k) (v : V) (s : List (K × V)) : find ((k, v) :: s) j = find s j := ite_eq_right h

/-- Store A: a list of bindings, a new one in front. -/
def lists (K V : Type) [DecidableEq K] : Store K V := ⟨List (K × V), [], find, fun k v s => (k, v) :: s⟩

/-- Store B: a total table. -/
def tables (K V : Type) [DecidableEq K] : Store K V :=
  ⟨K → Option V, fun _ => none, fun t => t, fun k v t j => if j = k then some v else t j⟩

/-- Remove every binding of a key. -/
def deleteAll (k : K) : List (K × V) → List (K × V)
  | [] => []
  | (j, v) :: s => if j = k then deleteAll k s else (j, v) :: deleteAll k s

/-- A list in which an update removes the old bindings of its key. -/
def tidy (K V : Type) [DecidableEq K] : Store K V := ⟨List (K × V), [], find, fun k v s => (k, v) :: deleteAll k s⟩

theorem find_deleteAll_same (k : K) : ∀ s : List (K × V), find (deleteAll k s) k = none
  | [] => rfl
  | (j, v) :: s => by
    unfold deleteAll; split
    · exact find_deleteAll_same k s
    · rename_i h; exact (find_there (fun e => h e.symm) v _).trans (find_deleteAll_same k s)

theorem find_deleteAll_other {j k : K} (h : j ≠ k) : ∀ s : List (K × V), find (deleteAll k s) j = find s j
  | [] => rfl
  | (i, v) :: s => by
    unfold deleteAll; split
    · rename_i e; subst e; exact (find_deleteAll_other h s).trans (find_there h v s).symm
    · unfold find; split
      · rfl
      · exact find_deleteAll_other h s

theorem lists_lawful : Lawful (lists K V) := ⟨fun _ => rfl, find_here, fun _ v s _ h => find_there h v s⟩
theorem tables_lawful : Lawful (tables K V) :=
  ⟨fun _ => rfl, fun _ _ _ => ite_eq_left rfl, fun _ _ _ _ h => ite_eq_right h⟩
theorem tidy_lawful : Lawful (tidy K V) := ⟨fun _ => rfl, fun k v _ => find_here k v _,
  fun _ v s _ h => (find_there h v _).trans (find_deleteAll_other h s)⟩

/-! ## The conversion to tables, and its uniqueness -/

/-- The table of a list. -/
def toTable (s : List (K × V)) : K → Option V := find s

/-- It keeps the lookups by definition, so a client runs alike on a list and on its table. -/
theorem toTable_agree (s : List (K × V)) : Agree (lists K V) (tables K V) s (toTable s) := fun _ => rfl

/-- The only map that keeps the lookups. -/
theorem toTable_unique (h : List (K × V) → K → Option V)
    (keeps : ∀ s, Agree (lists K V) (tables K V) s (h s)) (s : List (K × V)) (k : K) : h s k = toTable s k :=
  (keeps s k).symm

/-- Rebuild a state of any store from a list, the oldest binding first. -/
def replay (S : Store K V) : List (K × V) → S.State
  | [] => S.empty
  | (k, v) :: s => S.update k v (replay S s)

/-- **A map that keeps `empty` and `update` keeps the lookups**, for any lawful store. Nothing is asked about `lookup`. -/
theorem keeps_of_operations {S : Store K V} (hS : Lawful S) (h : List (K × V) → S.State)
    (he : Agree S S (h []) S.empty) (hu : ∀ k v s, Agree S S (h ((k, v) :: s)) (S.update k v (h s))) :
    ∀ s, Agree (lists K V) S s (h s)
  | [] => fun k => ((he k).trans (hS.empties k)).symm
  | (k, v) :: s => (lists_lawful.closed hS k v s (h s) (keeps_of_operations hS h he hu s)).trans (hu k v s).symm

/-- `replay` is such a map. -/
theorem replay_agree {S : Store K V} (hS : Lawful S) : ∀ s, Agree (lists K V) S s (replay S s) :=
  keeps_of_operations hS _ (fun _ => rfl) fun _ _ _ _ => rfl

/-- **So there is one such map, up to agreement.** With `S := tables` this is pointwise equality of tables. -/
theorem replay_unique {S : Store K V} (hS : Lawful S) (h : List (K × V) → S.State)
    (he : Agree S S (h []) S.empty) (hu : ∀ k v s, Agree S S (h ((k, v) :: s)) (S.update k v (h s)))
    (s : List (K × V)) : Agree S S (h s) (replay S s) :=
  (keeps_of_operations hS h he hu s).symm.trans (replay_agree hS s)

/-! ## No inverse on raw lists, and no `pop` on tables -/

/-- A list and the same list with a shadowed binding. -/
def bare (k : K) (v : V) : List (K × V) := [(k, v)]
def hidden (k : K) (v w : V) : List (K × V) := [(k, v), (k, w)]

theorem hidden_agree (k : K) (v w : V) : Agree (lists K V) (lists K V) (bare k v) (hidden k v w) := fun j => by
  show find _ j = find _ j
  unfold bare hidden find
  split
  · rfl
  · rename_i h; exact (find_there h w []).symm

/-- As functions the two tables are equal. Extensionality is used here, for the two theorems
below that quantify over every map, and in `client_by_table`. -/
theorem hidden_table (k : K) (v w : V) : toTable (bare k v) = toTable (hidden k v w) := funext (hidden_agree k v w)

/-- **No map inverts the conversion on every raw list**, as soon as there are a key and a value. -/
theorem no_raw_inverse (k : K) (v : V) : ¬ ∃ g : (K → Option V) → List (K × V), ∀ s, g (toTable s) = s :=
  fun ⟨g, h⟩ => by
    have e := (h (bare k v)).symm.trans ((congrArg g (hidden_table k v v)).trans (h (hidden k v v)))
    exact absurd (congrArg List.length e) (by simp [bare, hidden])

/-- The same without extensionality, for maps that treat tables with equal entries alike. -/
theorem no_raw_inverse_pointwise (k : K) (v : V) (g : (K → Option V) → List (K × V))
    (respects : ∀ t u, (∀ j, t j = u j) → g t = g u) : ¬ ∀ s, g (toTable s) = s := fun h => by
  have e := (h (bare k v)).symm.trans ((respects _ _ (hidden_agree k v v)).trans (h (hidden k v v)))
  exact absurd (congrArg List.length e) (by simp [bare, hidden])

/-- **No operation on tables is `pop`** (remove the first binding) for every list. -/
theorem no_table_pop (k : K) (v : V) :
    ¬ ∃ p : (K → Option V) → K → Option V, ∀ s j, p (toTable s) j = toTable s.tail j := fun ⟨p, h⟩ => by
  have e := (h (bare k v) k).symm.trans ((congrArg (p · k) (hidden_table k v v)).trans (h (hidden k v v) k))
  exact absurd (e.trans (find_here k v [])) (by simp [bare, toTable, find])

/-- Removing every binding of a key is an operation on tables. -/
theorem deleteAll_table (k : K) (s : List (K × V)) (j : K) :
    toTable (deleteAll k s) j = if j = k then none else toTable s j := by
  split
  · rename_i e; subst e; exact find_deleteAll_same j s
  · rename_i h; exact find_deleteAll_other h s

/-! ## Lists without shadowed bindings -/

/-- No key has two bindings. -/
def Distinct (s : List (K × V)) : Prop := (s.map Prod.fst).Nodup

theorem find_none {s : List (K × V)} {k : K} (h : k ∉ s.map Prod.fst) : find s k = none := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    obtain ⟨j, v⟩ := b
    simp only [List.map_cons, List.mem_cons, not_or] at h
    exact (find_there h.1 v s).trans (ih h.2)

theorem find_mem {s : List (K × V)} {k : K} {v : V} (h : find s k = some v) : (k, v) ∈ s := by
  induction s with
  | nil => cases h
  | cons b s ih =>
    obtain ⟨j, w⟩ := b
    unfold find at h
    split at h
    · rename_i e; cases h; subst e; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- Without shadows, the order doesn't matter to a lookup. -/
theorem find_perm {s s' : List (K × V)} (p : s.Perm s') : Distinct s → ∀ k, find s k = find s' k := by
  induction p with
  | nil => intro _ _; rfl
  | cons b _ ih =>
    intro d k
    unfold find
    split
    · rfl
    · exact ih (List.nodup_cons.mp d).2 k
  | swap b c s =>
    intro d k
    have ne : c.1 ≠ b.1 := fun e => (List.nodup_cons.mp d).1 (e ▸ List.mem_cons_self)
    simp only [find]
    split
    · rename_i e; subst e; rw [ite_eq_right ne]
    · rfl
  | trans p _ ih ih' => intro d k; exact (ih d k).trans (ih' ((p.map Prod.fst).nodup_iff.mp d) k)

/-- **Without shadows, agreement determines the list up to its order.** No list of all keys is needed. -/
theorem perm_of_agree : ∀ {s s' : List (K × V)}, Distinct s → Distinct s' →
    Agree (lists K V) (lists K V) s s' → s.Perm s'
  | [], [], _, _, _ => .nil
  | [], (k, v) :: s', _, _, a => nomatch (a k).trans (find_here k v s')
  | (k, v) :: s, _, d, d', a => by
    obtain ⟨l, r, rfl⟩ := List.append_of_mem (find_mem ((a k).symm.trans (find_here k v s)))
    have p : (l ++ (k, v) :: r).Perm ((k, v) :: (l ++ r)) := List.perm_middle
    have d'' : Distinct ((k, v) :: (l ++ r)) := (p.map Prod.fst).nodup_iff.mp d'
    refine .trans (.cons _ (perm_of_agree (List.nodup_cons.mp d).2 (List.nodup_cons.mp d'').2 fun j => ?_)) p.symm
    show find s j = find (l ++ r) j
    by_cases e : j = k
    · subst e; rw [find_none (List.nodup_cons.mp d).1, find_none (List.nodup_cons.mp d'').1]
    · exact (find_there e v s).symm.trans ((a j).trans ((find_perm p d' j).trans (find_there e v _)))

theorem deleteAll_keys {k : K} {s : List (K × V)} {j : K} (h : j ∈ (deleteAll k s).map Prod.fst) :
    j ≠ k ∧ j ∈ s.map Prod.fst := by
  induction s with
  | nil => cases h
  | cons b s ih =>
    obtain ⟨i, v⟩ := b
    unfold deleteAll at h
    split at h
    · exact ⟨(ih h).1, List.mem_cons_of_mem _ (ih h).2⟩
    · rename_i ne
      rcases List.mem_cons.mp h with e | h
      · subst e; exact ⟨ne, List.mem_cons_self⟩
      · exact ⟨(ih h).1, List.mem_cons_of_mem _ (ih h).2⟩

/-- `tidy` keeps its lists without shadows. -/
theorem tidy_distinct (k : K) (v : V) {s : List (K × V)} (d : Distinct s) :
    Distinct ((tidy K V).update k v s) := by
  refine List.nodup_cons.mpr ⟨fun h => (deleteAll_keys h).1 rfl, ?_⟩
  induction s with
  | nil => exact .nil
  | cons b s ih =>
    unfold deleteAll; split
    · exact ih (List.nodup_cons.mp d).2
    · exact List.nodup_cons.mpr
        ⟨fun h => (List.nodup_cons.mp d).1 (deleteAll_keys h).2, ih (List.nodup_cons.mp d).2⟩

/-! ## A list of all keys, and normal forms -/

/-- The bindings of a table at the listed keys, in that order. Absent entries are left out. -/
def listed (t : K → Option V) : List K → List (K × V)
  | [] => []
  | k :: ks => match t k with
    | some v => (k, v) :: listed t ks
    | none => listed t ks

omit [DecidableEq K] in
theorem listed_keys {t : K → Option V} {ks : List K} {j : K} (h : j ∈ (listed t ks).map Prod.fst) : j ∈ ks := by
  induction ks with
  | nil => cases h
  | cons k ks ih =>
    unfold listed at h
    split at h
    · rcases List.mem_cons.mp h with e | h
      · subst e; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)
    · exact List.mem_cons_of_mem _ (ih h)

/-- A listed key is found with its entry, however often it is listed. -/
theorem find_listed {t : K → Option V} {ks : List K} {j : K} (h : j ∈ ks) : find (listed t ks) j = t j := by
  induction ks with
  | nil => cases h
  | cons k ks ih =>
    by_cases e : j = k
    · subst e
      unfold listed; split
      · rename_i v hv; exact (find_here j v _).trans hv.symm
      · rename_i hv
        by_cases m : j ∈ ks
        · exact ih m
        · exact (find_none fun h => m (listed_keys h)).trans hv.symm
    · have m : j ∈ ks := (List.mem_cons.mp h).resolve_left e
      unfold listed; split
      · exact (find_there e _ _).trans (ih m)
      · exact ih m

omit [DecidableEq K] in
theorem listed_congr {t u : K → Option V} : ∀ {ks : List K}, (∀ k ∈ ks, t k = u k) → listed t ks = listed u ks
  | [], _ => rfl
  | k :: ks, h => by
    simp only [listed, h k List.mem_cons_self, listed_congr fun j m => h j (List.mem_cons_of_mem _ m)]

omit [DecidableEq K] in
theorem listed_distinct {t : K → Option V} : ∀ {ks : List K}, ks.Nodup → Distinct (listed t ks)
  | [], _ => .nil
  | k :: ks, d => by
    unfold listed; split
    · exact List.nodup_cons.mpr ⟨fun h => (List.nodup_cons.mp d).1 (listed_keys h),
        listed_distinct (List.nodup_cons.mp d).2⟩
    · exact listed_distinct (List.nodup_cons.mp d).2

/-- All keys, each once. -/
structure Enumeration (K : Type) where
  keys : List K
  nodup : keys.Nodup
  complete : ∀ k, k ∈ keys

/-- The list of a table. -/
def expand (E : Enumeration K) (t : K → Option V) : List (K × V) := listed t E.keys

/-- **Table to list to table recovers every entry.** -/
theorem expand_agree (E : Enumeration K) (t : K → Option V) : Agree (lists K V) (tables K V) (expand E t) t :=
  fun k => find_listed (E.complete k)

/-- The normal form of a list: to its table and back. -/
def normal (E : Enumeration K) (s : List (K × V)) : List (K × V) := expand E (toTable s)

/-- **List to table to list** gives a list that agrees. -/
theorem normal_agree (E : Enumeration K) (s : List (K × V)) : Agree (lists K V) (lists K V) (normal E s) s :=
  expand_agree E (toTable s)

/-- **Equal lookups have equal normal forms**, at one enumeration. -/
theorem normal_eq (E : Enumeration K) {s s' : List (K × V)} (a : Agree (lists K V) (lists K V) s s') :
    normal E s = normal E s' := listed_congr fun k _ => a k

theorem normal_iff (E : Enumeration K) (s s' : List (K × V)) :
    normal E s = normal E s' ↔ Agree (lists K V) (lists K V) s s' :=
  ⟨fun e k => (normal_agree E s k).symm.trans ((congrArg (find · k) e).trans (normal_agree E s' k)), normal_eq E⟩

theorem normal_idempotent (E : Enumeration K) (s : List (K × V)) : normal E (normal E s) = normal E s :=
  normal_eq E (normal_agree E s)

theorem normal_distinct (E : Enumeration K) (s : List (K × V)) : Distinct (normal E s) := listed_distinct E.nodup

/-- A list whose keys stand in the enumeration's order is its own normal form. -/
theorem normal_fixes (E : Enumeration K) (s : List (K × V)) (h : (s.map Prod.fst).Sublist E.keys) :
    normal E s = s := by
  suffices ∀ (ks : List K) (s : List (K × V)), ks.Nodup → (s.map Prod.fst).Sublist ks → listed (find s) ks = s from
    this E.keys s E.nodup h
  intro ks
  induction ks with
  | nil => intro s _ h; cases s with
    | nil => rfl
    | cons b s => cases h
  | cons k ks ih =>
    intro s dk h
    obtain ⟨nk, d⟩ := List.nodup_cons.mp dk
    cases s with
    | nil =>
      show listed (find []) ks = []
      exact ih [] d (List.nil_sublist _)
    | cons b s =>
      obtain ⟨j, v⟩ := b
      cases h with
      | cons _ h =>
        have ne : k ∉ ((j, v) :: s).map Prod.fst := fun m => nk (h.subset m)
        unfold listed; rw [find_none ne]; exact ih _ d h
      | cons_cons _ h =>
        unfold listed; rw [find_here]
        exact congrArg _ ((listed_congr fun i m => find_there (fun (e : i = j) => nk (e ▸ m)) v s).trans (ih s d h))

/-- **Another enumeration** gives a list that agrees, and that is a rearrangement. -/
theorem normal_order (E E' : Enumeration K) (s : List (K × V)) :
    Agree (lists K V) (lists K V) (normal E s) (normal E' s) ∧ (normal E s).Perm (normal E' s) :=
  have a := (normal_agree E s).trans (normal_agree E' s).symm
  ⟨a, perm_of_agree (normal_distinct E s) (normal_distinct E' s) a⟩

/-- The store that normalises after each update. -/
def normals (E : Enumeration K) (V : Type) : Store K V :=
  ⟨List (K × V), [], find, fun k v s => normal E ((k, v) :: s)⟩

theorem normals_lawful (E : Enumeration K) : Lawful (normals E V) := ⟨fun _ => rfl,
  fun k v s => (normal_agree E _ k).trans (find_here k v s),
  fun _ v s j h => (normal_agree E _ j).trans (find_there h v s)⟩

/-! ## The same client statement by two routes -/

/-- By simulation: one induction, from any two lists that agree. -/
theorem client_direct {A : Type} (c : Client K V A) {s s' : List (K × V)} (a : Agree (lists K V) (lists K V) s s') :
    (run (lists K V) c s).value = (run (lists K V) c s').value :=
  (run_agree (lists_lawful.closed lists_lawful) c s s' a).value

/-- Through the table. The two tables are *equal*, so nothing is proved about them; but each list must still be
compared with its table, by the same simulation. -/
theorem client_by_table {A : Type} (c : Client K V A) {s s' : List (K × V)} (a : Agree (lists K V) (lists K V) s s') :
    (run (lists K V) c s).value = (run (lists K V) c s').value := by
  have sim := fun s => (run_agree (lists_lawful.closed tables_lawful) c s (toTable s) (toTable_agree s)).value
  have e : toTable s = toTable s' := funext a
  exact (sim s).trans (e ▸ (sim s').symm)

/-- **Where uniqueness saves a proof**: any function of the normal form, a client or not, gives equal results,
and nothing is proved about the function. -/
theorem observer_of_normal {B : Type} (E : Enumeration K) (f : List (K × V) → B) {s s' : List (K × V)}
    (a : Agree (lists K V) (lists K V) s s') : f (normal E s) = f (normal E s') := congrArg f (normal_eq E a)

end Stores

end Cleap.REP4
