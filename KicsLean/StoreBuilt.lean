import KicsLean.IndexedRounds
theorem CleapLibraryModule.KicsLean.StoreBuilt.runtime : True := trivial

/-!
# KicsLean.StoreBuilt: the premises of a run, discharged (step S4, half A: A1, A2)

doc/TASK-S4.md T1–T4, E1–E4.

* **E1, the model** (`holds_store_model`): a valuation that is coherent, satisfies the map and makes
  the log true gives a model of the exact store and the log's atoms, namely its own environment on
  the store's columns. The run theorems get corollaries without the model premise
  (`run_witnessed_noModel`, …).
* **E2, E3, the store** (`exactStore_of_valid`): for every valid branch the exact store of its log's
  columns is built. Along a chain an alias keeps the type code and a successor's field is a number,
  by compatibility (`itr_nat`); the interned set is closed, by pigeonhole on the map's keys
  (`chain_closed`). No acyclicity and no model are used (T3).
* **E4** (`run_witnessed_valid`, …): the run corollaries with neither the model nor the store
  premise, for a derivation (whose leaf is valid).
-/

namespace KicsLean

open Linear

/-! ## E1: the model premise is redundant -/

section Model

variable {S : TypingCtx}

/-- **E1, the model.** A coherent valuation that satisfies the map and makes the log true reads, on
the store's columns, a model of the exact store and the log's atoms. -/
theorem holds_store_model {D : DecisionMap} {A : AtomLog} {E : ExactStore}
    (hE : exactStore S D A.cols = some E) {σ : Valuation} (hσ : Coherent σ) (hD : σ ⊨ D)
    (hA : A.AllTrue σ) : Linear.Models (envAt σ E.cols) (E.atoms ++ A.toAtoms) := by
  obtain ⟨hN, hM⟩ := AtomLog.true_iff.mp hA
  obtain ⟨hm, hagree⟩ := exactStore_sound hσ hD hN hE
  exact models_append.mpr ⟨hm, (models_congr A.atomsWithin hagree).mpr hM⟩

/-- E1 for a valid branch that holds: the store of its canonized log (step S7). -/
theorem Branch.Holds.storeModel {b : Branch} {σ : Valuation} (hH : b.Holds S σ) (hV : b.Valid S)
    {E : ExactStore} (hE : exactStore S b.map b.clog.cols = some E) :
    Linear.Models (envAt σ E.cols) (E.atoms ++ b.clog.toAtoms) :=
  holds_store_model hE hH.coherent hH.sat ((hV.allTrue_clog hH.coherent hH.sat).mpr hH.atoms)

end Model

/-! ## E2: chains through a compatible map -/

namespace Linear

/-- One step of a chain: an alias to its target, a successor to its field. -/
def nextOf (D : DecisionMap) (u : ID) : Option ID :=
  match lookupDec u D with
  | some (.alias j) => some j
  | some (.ctor 1 1) => some (.arg 0 u)
  | _ => none

theorem chainF_succ (D : DecisionMap) (f : Nat) (u : ID) :
    chainF D (f + 1) u = u :: match nextOf D u with
      | some v => chainF D f v
      | none => [] := by
  simp only [chainF, nextOf]
  split <;> simp_all

/-- The `k`-th element of the chain from `u`, if it gets there. -/
def itr (D : DecisionMap) : Nat → ID → Option ID
  | 0, u => some u
  | k + 1, u => (nextOf D u).bind (itr D k)

theorem mem_chainF (D : DecisionMap) : ∀ (f : Nat) (u x : ID),
    x ∈ chainF D f u ↔ ∃ k, k < f ∧ itr D k u = some x
  | 0, u, x => by simp [chainF]
  | f + 1, u, x => by
    rw [chainF_succ]
    constructor
    · intro h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨0, Nat.zero_lt_succ _, rfl⟩
      · cases hn : nextOf D u with
        | none => rw [hn] at h; cases h
        | some v =>
          rw [hn] at h
          obtain ⟨k, hk, hi⟩ := (mem_chainF D f v x).mp h
          exact ⟨k + 1, Nat.succ_lt_succ hk, by simp [itr, hn, hi]⟩
    · rintro ⟨k, hk, hi⟩
      match k, hk, hi with
      | 0, _, hi => cases hi; exact List.mem_cons_self ..
      | k + 1, hk, hi =>
        refine List.mem_cons_of_mem _ ?_
        simp only [itr] at hi
        cases hn : nextOf D u with
        | none => rw [hn] at hi; cases hi
        | some v =>
          rw [hn] at hi
          simp only [Option.bind_some] at hi
          exact (mem_chainF D f v x).mpr ⟨k, Nat.lt_of_succ_lt_succ hk, hi⟩

theorem itr_add (D : DecisionMap) : ∀ (a b : Nat) (u : ID),
    itr D (a + b) u = (itr D a u).bind (itr D b)
  | 0, b, u => by simp [itr]
  | a + 1, b, u => by
    rw [Nat.add_right_comm]
    simp only [itr]
    cases nextOf D u with
    | none => rfl
    | some v => simp only [Option.bind_some]; exact itr_add D a b v

theorem itr_succ' (D : DecisionMap) (k : Nat) (u : ID) :
    itr D (k + 1) u = (itr D k u).bind (nextOf D) := by
  rw [itr_add]
  cases itr D k u with
  | none => rfl
  | some v => simp only [Option.bind_some, itr]; cases nextOf D v <;> rfl

theorem itr_some_of_le (D : DecisionMap) {u : ID} : ∀ {i k : Nat}, i ≤ k →
    (itr D k u).isSome = true → (itr D i u).isSome = true := by
  intro i k hik
  induction k with
  | zero => intro h; rwa [Nat.le_zero.mp hik]
  | succ k ih =>
    intro h
    rcases Nat.lt_or_eq_of_le hik with hlt | rfl
    · refine ih (Nat.le_of_lt_succ hlt) ?_
      rw [itr_succ'] at h
      cases hk : itr D k u with
      | none => rw [hk] at h; cases h
      | some _ => rfl
    · exact h

theorem lookupDec_key {D : DecisionMap} {u : ID} {d : Decision} (h : lookupDec u D = some d) :
    u ∈ D.map Prod.fst :=
  List.mem_map.mpr ⟨(u, d), lookupDec_mem h, rfl⟩

theorem nextOf_key {D : DecisionMap} {u v : ID} (h : nextOf D u = some v) : u ∈ D.map Prod.fst := by
  unfold nextOf at h
  split at h
  · rename_i hl; exact lookupDec_key hl
  · rename_i hl; exact lookupDec_key hl
  · cases h

/-- Remove the first occurrence of `x`. -/
def rmOne (x : ID) : List ID → List ID
  | [] => []
  | y :: ys => if y = x then ys else y :: rmOne x ys

theorem rmOne_length {x : ID} : ∀ {K : List ID}, x ∈ K → (rmOne x K).length + 1 = K.length
  | y :: ys, h => by
    simp only [rmOne]
    by_cases e : y = x
    · rw [ite_eq_left e]; rfl
    · rw [ite_eq_right e]
      have : x ∈ ys := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm e
        · exact h
      simp only [List.length_cons]
      rw [rmOne_length this]

theorem mem_rmOne {x y : ID} (hne : y ≠ x) : ∀ {K : List ID}, y ∈ K → y ∈ rmOne x K
  | z :: zs, h => by
    simp only [rmOne]
    by_cases e : z = x
    · rw [ite_eq_left e]
      rcases List.mem_cons.mp h with h | h
      · exact absurd (h.trans e) hne
      · exact h
    · rw [ite_eq_right e]
      rcases List.mem_cons.mp h with h | h
      · rw [h]; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (mem_rmOne hne h)

/-- A list without repetition inside another is no longer. -/
theorem length_le_of_nodup_subset : ∀ {L K : List ID}, L.Nodup → (∀ x ∈ L, x ∈ K) →
    L.length ≤ K.length
  | [], _, _, _ => Nat.zero_le _
  | x :: L, K, hn, hs => by
    have hn' := List.nodup_cons.mp hn
    have hx : x ∈ K := hs x (List.mem_cons_self ..)
    have hL : ∀ y ∈ L, y ∈ rmOne x K := fun y hy =>
      mem_rmOne (fun (e : y = x) => hn'.1 (e ▸ hy)) (hs y (List.mem_cons_of_mem _ hy))
    have := length_le_of_nodup_subset hn'.2 hL
    have hk := rmOne_length hx
    simp only [List.length_cons]
    omega

/-- `g (n − 1), …, g 0`. -/
def revVals (g : Nat → ID) : Nat → List ID
  | 0 => []
  | n + 1 => g n :: revVals g n

theorem mem_revVals {g : Nat → ID} {x : ID} : ∀ {n}, x ∈ revVals g n → ∃ i, i < n ∧ g i = x
  | n + 1, h => by
    rcases List.mem_cons.mp h with h | h
    · exact ⟨n, Nat.lt_succ_self n, h.symm⟩
    · obtain ⟨i, hi, he⟩ := mem_revVals h
      exact ⟨i, Nat.lt_succ_of_lt hi, he⟩

theorem length_revVals (g : Nat → ID) : ∀ n, (revVals g n).length = n
  | 0 => rfl
  | n + 1 => by simp only [revVals, List.length_cons, length_revVals g n]

/-- **Pigeonhole** for a function on `0 … n − 1`: no repetition, or two indices with one value. -/
theorem nodup_revVals_of (g : Nat → ID) :
    ∀ n, (¬ ∃ j, j < n ∧ ∃ i, i < j ∧ g i = g j) → (revVals g n).Nodup
  | 0, _ => List.nodup_nil
  | n + 1, h => by
    refine List.nodup_cons.mpr ⟨fun hm => ?_,
      nodup_revVals_of g n fun ⟨j, hj, i, hi, he⟩ => h ⟨j, Nat.lt_succ_of_lt hj, i, hi, he⟩⟩
    obtain ⟨i, hi, he⟩ := mem_revVals hm
    exact h ⟨n, Nat.lt_succ_self n, i, hi, he⟩

/-- **The interned set is closed** (E2): a successor of an element of a chain of fuel
`D.length + 1` is in the chain. -/
theorem chain_closed (D : DecisionMap) {w x v : ID} (hx : x ∈ chainF D (D.length + 1) w)
    (hv : nextOf D x = some v) : v ∈ chainF D (D.length + 1) w := by
  obtain ⟨k, hk, hi⟩ := (mem_chainF D _ w x).mp hx
  have hk1 : itr D (k + 1) w = some v := by rw [itr_succ', hi]; exact hv
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | heq
  · exact (mem_chainF D _ w v).mpr ⟨k + 1, Nat.succ_lt_succ hlt, hk1⟩
  · subst heq
    let N := D.length
    -- every iterate up to `N` is some ID with a successor, hence a key
    let g : Nat → ID := fun i => (itr D i w).getD w
    have hsome : ∀ i, i ≤ N + 1 → itr D i w = some (g i) := fun i hi => by
      have := itr_some_of_le D hi (by rw [hk1]; rfl)
      simp only [g]
      cases h : itr D i w with
      | none => rw [h] at this; cases this
      | some y => rfl
    have hkey : ∀ i, i ≤ N → g i ∈ D.map Prod.fst := fun i hi => by
      have h1 := hsome (i + 1) (by omega)
      rw [itr_succ', hsome i (by omega)] at h1
      exact nextOf_key h1
    by_cases hdup : ∃ j, j < N + 1 ∧ ∃ i, i < j ∧ g i = g j
    · obtain ⟨j, hj, i, hij, he⟩ := hdup
      -- the chain repeats from `i` with period `j - i`
      have hper : itr D (j + (N + 1 - j)) w = itr D (i + (N + 1 - j)) w := by
        rw [itr_add, itr_add, hsome j (by omega), hsome i (by omega), he]
      have e1 : j + (N + 1 - j) = N + 1 := by omega
      rw [e1, hk1] at hper
      exact (mem_chainF D _ w v).mpr ⟨i + (N + 1 - j), by omega, hper.symm⟩
    · have hnd := nodup_revVals_of g (N + 1) hdup
      have hsub : ∀ y ∈ revVals g (N + 1), y ∈ D.map Prod.fst := fun y hy => by
        obtain ⟨i, hi, rfl⟩ := mem_revVals hy
        exact hkey i (Nat.le_of_lt_succ hi)
      have := length_le_of_nodup_subset hnd hsub
      rw [length_revVals, List.length_map] at this
      omega

variable {S : TypingCtx}

/-- In a compatible map, a number ID's entry is in the Peano part: none, zero, successor or an
alias. -/
theorem nat_entry {D : DecisionMap} (hC : Compatible S D) {u : ID} (hu : typeCodeOf S u = some .nat)
    {d : Decision} (hd : lookupDec u D = some d) :
    d = .ctor 0 0 ∨ d = .ctor 1 1 ∨ ∃ j, d = .alias j ∧ typeCodeOf S j = some .nat := by
  have hok := hC _ (lookupDec_mem hd)
  cases d with
  | ctor k a =>
    simp only [DecisionOK, CtorOK, hu] at hok
    obtain ⟨fs, hfs, hl⟩ := hok
    match k, hfs with
    | 0, hfs => simp [TypeCode.ctors] at hfs; subst hfs; subst hl; exact .inl rfl
    | 1, hfs => simp [TypeCode.ctors] at hfs; subst hfs; subst hl; exact .inr (.inl rfl)
    | k + 2, hfs => simp [TypeCode.ctors] at hfs
  | alias j =>
    simp only [DecisionOK, AliasOK, hu] at hok
    obtain ⟨s, hs, hj⟩ := hok
    cases hs
    exact .inr (.inr ⟨j, rfl, hj⟩)

/-- A step of a chain keeps the number type code. -/
theorem nextOf_nat {D : DecisionMap} (hC : Compatible S D) {u v : ID}
    (hu : typeCodeOf S u = some .nat) (h : nextOf D u = some v) : typeCodeOf S v = some .nat := by
  unfold nextOf at h
  split at h
  · rename_i j hl
    cases h
    rcases nat_entry hC hu hl with h | h | ⟨j', he, hj⟩
    · cases h
    · cases h
    · cases he; exact hj
  · cases h
    simp [typeCodeOf_arg, hu, TypeCode.field]
  · cases h

/-- **E2, typing along a chain.** -/
theorem itr_nat {D : DecisionMap} (hC : Compatible S D) {w : ID} (hw : typeCodeOf S w = some .nat) :
    ∀ (k : Nat) {x : ID}, itr D k w = some x → typeCodeOf S x = some .nat
  | 0, x, h => by cases h; exact hw
  | k + 1, x, h => by
    rw [itr_succ'] at h
    cases hk : itr D k w with
    | none => rw [hk] at h; cases h
    | some y => rw [hk] at h; exact nextOf_nat hC (itr_nat hC hw k hk) h

theorem mem_dedupAux_of : ∀ {seen L : List ID} {u : ID}, u ∈ L → u ∈ seen ∨ u ∈ dedupAux seen L
  | _, [], _, h => by cases h
  | seen, v :: vs, u, h => by
    simp only [dedupAux]
    split
    · rename_i hc
      rcases List.mem_cons.mp h with rfl | h
      · exact .inl (List.contains_iff_mem.mp hc)
      · exact mem_dedupAux_of h
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inr (List.mem_cons_self ..)
      · rcases mem_dedupAux_of (seen := v :: seen) h with h | h
        · rcases List.mem_cons.mp h with rfl | h
          · exact .inr (List.mem_cons_self ..)
          · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)

/-- The interned IDs are exactly the elements of the chains from the listed variables. -/
theorem mem_interned {D : DecisionMap} {vars : List ID} {u : ID} :
    u ∈ interned D vars ↔ ∃ w ∈ vars, u ∈ chainF D (D.length + 1) w := by
  constructor
  · intro h
    rcases List.mem_append.mp h with h | h
    · exact ⟨u, h, (mem_chainF D _ u u).mpr ⟨0, Nat.zero_lt_succ _, rfl⟩⟩
    · obtain ⟨h1, -⟩ := mem_dedupAux h
      exact List.mem_flatMap.mp h1
  · rintro ⟨w, hw, hu⟩
    rcases mem_dedupAux_of (seen := vars) (List.mem_flatMap.mpr ⟨w, hw, hu⟩) with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ h

/-- **E3 for a log in raw scope.** For a branch whose references are in the raw scope of its map,
the exact store of its log's columns is built. -/
theorem exactStore_of_scoped {b : Branch} (hV : b.ScopedValid S) :
    ∃ E, exactStore S b.map b.log.cols = some E := by
  have hcols : ∀ x ∈ b.log.cols, b.map.ScopedIn x ∧ typeCodeOf S x = some .nat := fun x hx => by
    have hx' : x ∈ b.log.refs := mem_nubID.mp hx
    obtain ⟨e, he, hxe⟩ := List.mem_flatMap.mp hx'
    exact hV.refs e he x hxe
  have hint : ∀ u ∈ interned b.map b.log.cols, ∃ w ∈ b.log.cols,
      u ∈ chainF b.map (b.map.length + 1) w ∧ typeCodeOf S u = some .nat := fun u hu => by
    obtain ⟨w, hw, hu⟩ := mem_interned.mp hu
    obtain ⟨k, -, hk⟩ := (mem_chainF _ _ w u).mp hu
    exact ⟨w, hw, hu, itr_nat hV.compat (hcols w hw).2 k hk⟩
  have hok : exactOK S b.map b.log.cols = true := by
    simp only [exactOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq]
    refine ⟨⟨⟨nodup_nubID _, fun x hx => scopedInB_complete _ x (hcols x hx).1⟩,
      fun u hu => ?_⟩, fun u hu => ?_⟩
    · obtain ⟨-, -, -, h⟩ := hint u hu; exact h
    obtain ⟨w, hw, hcw, hnat⟩ := hint u hu
    have hnext : ∀ v, nextOf b.map u = some v → (interned b.map b.log.cols).contains v = true :=
      fun v hv => List.contains_iff_mem.mpr (mem_interned.mpr ⟨w, hw, chain_closed _ hcw hv⟩)
    unfold entryOK
    cases hl : lookupDec u b.map with
    | none => rfl
    | some d =>
      rcases nat_entry hV.compat hnat hl with rfl | rfl | ⟨j, rfl, -⟩
      · rfl
      · exact hnext _ (by simp [nextOf, hl])
      · exact hnext _ (by simp [nextOf, hl])
  exact ⟨_, by unfold exactStore; rw [ite_eq_left hok]⟩

/-- **E3, the store theorem** (T2). For a valid branch, the exact store of its canonized log's
columns is built (step S7: the canonized log is in raw scope, `Branch.Valid.canonize`). It is about
construction: it holds for an unsatisfiable branch too. -/
theorem exactStore_of_valid {b : Branch} (hV : b.Valid S) :
    ∃ E, exactStore S b.map b.clog.cols = some E :=
  exactStore_of_scoped hV.canonize

end Linear

/-! ## E1, E4: the run without the model and store premises -/

section Run

variable {α β : Type} [NonDet α] [Normalize α] [ApproxOrder α] [Semantics α β] [Simulates α β] [TermTyping α β] [BranchTerm α β] [LawfulBProbe α] (S : TypingCtx)

/-- **E1 for N3**: the store's model premise dropped (the valuation of the derivation gives it). -/
theorem run_witnessed_noModel (closer : List Atom → Option Comb) (slice : Nat) (P : Refining α)
    {n : Nat} {σ : Valuation} {A d : Nat} (hA : ∀ m, n ≤ m → BBranching S (P.run m Supply.root) A)
    {b : Branch} {v : α} (hD : JDerivation S (P.run n Supply.root) σ d b v)
    (hne : b.log.isEmpty = false) {E : ExactStore} (hE : exactStore S b.map b.clog.cols = some E) :
    ∃ J, ∀ j, J ≤ j → ∃ m, ⟨⟨v, b⟩, .witnessed m⟩ ∈
      (roundI S slice (refSchedule closer) P.run j).candidates ∧ b.Holds S σ :=
  run_witnessed S closer slice P hA hD hne hE (hD.1.holds_end.storeModel (JPath.valid_end S hD.1) hE)

/-- **E1 for N4.** -/
theorem run_stream_noModel (closer : List Atom → Option Comb) (slice : Nat) (P : Refining α)
    {n : Nat} {σ : Valuation} {A d : Nat} (hA : ∀ m, n ≤ m → BBranching S (P.run m Supply.root) A)
    {b : Branch} {v : α} (hD : JDerivation S (P.run n Supply.root) σ d b v)
    (hne : b.log.isEmpty = false) {E : ExactStore} (hE : exactStore S b.map b.clog.cols = some E) :
    ∃ J, ∀ k j, J ≤ j → j ≤ k → ∃ m, (j, 2 ^ j, ⟨⟨v, b⟩, .witnessed m⟩) ∈
      (searchIStages S slice (refSchedule closer) false P.run (List.range (k + 1))
        IRounds.start).witnesses ∧ b.Holds S σ :=
  run_stream S closer slice P hA hD hne hE (hD.1.holds_end.storeModel (JPath.valid_end S hD.1) hE)

/-- **E4 for N3**: neither the model nor the store premise; the leaf of a derivation is valid. -/
theorem run_witnessed_valid (closer : List Atom → Option Comb) (slice : Nat) (P : Refining α)
    {n : Nat} {σ : Valuation} {A d : Nat} (hA : ∀ m, n ≤ m → BBranching S (P.run m Supply.root) A)
    {b : Branch} {v : α} (hD : JDerivation S (P.run n Supply.root) σ d b v)
    (hne : b.log.isEmpty = false) :
    ∃ J, ∀ j, J ≤ j → ∃ m, ⟨⟨v, b⟩, .witnessed m⟩ ∈
      (roundI S slice (refSchedule closer) P.run j).candidates ∧ b.Holds S σ := by
  obtain ⟨E, hE⟩ := Linear.exactStore_of_valid (JPath.valid_end S hD.1)
  exact run_witnessed_noModel S closer slice P hA hD hne hE

/-- **E4 for N4.** -/
theorem run_stream_valid (closer : List Atom → Option Comb) (slice : Nat) (P : Refining α)
    {n : Nat} {σ : Valuation} {A d : Nat} (hA : ∀ m, n ≤ m → BBranching S (P.run m Supply.root) A)
    {b : Branch} {v : α} (hD : JDerivation S (P.run n Supply.root) σ d b v)
    (hne : b.log.isEmpty = false) :
    ∃ J, ∀ k j, J ≤ j → j ≤ k → ∃ m, (j, 2 ^ j, ⟨⟨v, b⟩, .witnessed m⟩) ∈
      (searchIStages S slice (refSchedule closer) false P.run (List.range (k + 1))
        IRounds.start).witnesses ∧ b.Holds S σ := by
  obtain ⟨E, hE⟩ := Linear.exactStore_of_valid (JPath.valid_end S hD.1)
  exact run_stream_noModel S closer slice P hA hD hne hE

/-- **E4 for N5.** -/
theorem run_stream_stop_valid (closer : List Atom → Option Comb) (slice : Nat) (P : Refining α)
    (hG : ∀ n, Simulates.Good [] (P.run n Supply.root))
    (ht : ∀ n, TermTyping.Typed S (P.run n Supply.root)) {n : Nat}
    {σ : Valuation} {A d : Nat} (hA : ∀ m, n ≤ m → BBranching S (P.run m Supply.root) A)
    {b : Branch} {v : α} (hD : JDerivation S (P.run n Supply.root) σ d b v)
    (hne : b.log.isEmpty = false) :
    ∃ J, ∀ k, J ≤ k →
      let R := searchIStages S slice (refSchedule closer) true P.run (List.range (k + 1))
        IRounds.start
      (∃ j m, J ≤ j ∧ j ≤ k ∧ (j, 2 ^ j, ⟨⟨v, b⟩, .witnessed m⟩) ∈ R.witnesses) ∨
      (R.last.exhaustive = true ∧ ∀ w : β, Instance σ v w →
        ∃ c ∈ R.last.candidates, c.answer.branch.Holds S σ ∧ Instance σ c.answer.value w ∧
          ∃ m, c.label = .witnessed m) := by
  obtain ⟨E, hE⟩ := Linear.exactStore_of_valid (JPath.valid_end S hD.1)
  exact run_stream_stop S closer slice P hG ht hA hD hne hE (hD.1.holds_end.storeModel (JPath.valid_end S hD.1) hE)

/-! ## T11: the empty log (S4 Q3)

A leaf whose log is empty is labelled `witnessed []` without the solver, the store or a model
(`leafLabel`'s first case). So a derivation ending at such a leaf is covered in every round whose
node budget reaches `width A d`, at any credit and with any solver; with the non-empty case
(`run_witnessed_valid`) that drops the log premise (`run_witnessed_any`). -/

omit [ApproxOrder α] [LawfulBProbe α] in
/-- **T11, one round.** -/
theorem witnessed_of_derivation_empty (solver : List Atom → Verdict) (slice : Nat) {t : α}
    {σ : Valuation} {A d : Nat} (hA : BBranching S t A) {b : Branch} {v : α}
    (hD : JDerivation S t σ d b v) (he : b.log.isEmpty = true) (credit : Nat) {budget : Nat}
    (hb : width A d ≤ budget) :
    ⟨⟨v, b⟩, .witnessed []⟩ ∈ (searchP S solver credit slice t budget).candidates ∧ b.Holds S σ := by
  obtain ⟨k, _, hx, _, _⟩ := local_discovery S solver slice t hA hD credit hb
  refine ⟨mem_searchP_of solver slice hx ?_, hD.1.holds_end⟩
  unfold leafLabel
  rw [ite_eq_left he]

/-- **T11, the run** (E12's statement for a plain alternative): from the stage where the fuel
reaches the derivation's and the node budget its width, every round has the leaf witnessed by the
empty model. -/
theorem run_witnessed_empty (closer : List Atom → Option Comb) (slice : Nat) (P : Refining α)
    {n : Nat} {σ : Valuation} {A d : Nat} (hA : ∀ m, n ≤ m → BBranching S (P.run m Supply.root) A)
    {b : Branch} {v : α} (hD : JDerivation S (P.run n Supply.root) σ d b v)
    (he : b.log.isEmpty = true) :
    ∃ J, ∀ j, J ≤ j → ⟨⟨v, b⟩, .witnessed []⟩ ∈
      (roundI S slice (refSchedule closer) P.run j).candidates ∧ b.Holds S σ := by
  refine ⟨n + width A d, fun j hj => ?_⟩
  have hlt := lt_two_pow_self' j
  have hle : n ≤ 2 ^ j := by omega
  exact witnessed_of_derivation_empty S (refSolverC closer j) slice (hA _ hle) (hD.refine S P hle)
    he (2 ^ j) (show width A d ≤ 2 ^ j by omega)

/-- **E10's run step**, with no premise on the log: a derivation is covered by a witnessed
candidate in every round from some stage on, whether its leaf's log is empty (T11) or not (E4). -/
theorem run_witnessed_any (closer : List Atom → Option Comb) (slice : Nat) (P : Refining α)
    {n : Nat} {σ : Valuation} {A d : Nat} (hA : ∀ m, n ≤ m → BBranching S (P.run m Supply.root) A)
    {b : Branch} {v : α} (hD : JDerivation S (P.run n Supply.root) σ d b v) :
    ∃ J, ∀ j, J ≤ j → ∃ m, ⟨⟨v, b⟩, .witnessed m⟩ ∈
      (roundI S slice (refSchedule closer) P.run j).candidates ∧ b.Holds S σ := by
  cases he : b.log.isEmpty with
  | false => exact run_witnessed_valid S closer slice P hA hD he
  | true =>
    obtain ⟨J, hJ⟩ := run_witnessed_empty S closer slice P hA hD he
    exact ⟨J, fun j hj => ⟨[], hJ j hj⟩⟩

/-- **N4 with no premise on the log.** -/
theorem run_stream_any (closer : List Atom → Option Comb) (slice : Nat) (P : Refining α)
    {n : Nat} {σ : Valuation} {A d : Nat} (hA : ∀ m, n ≤ m → BBranching S (P.run m Supply.root) A)
    {b : Branch} {v : α} (hD : JDerivation S (P.run n Supply.root) σ d b v) :
    ∃ J, ∀ k j, J ≤ j → j ≤ k → ∃ m, (j, 2 ^ j, ⟨⟨v, b⟩, .witnessed m⟩) ∈
      (searchIStages S slice (refSchedule closer) false P.run (List.range (k + 1))
        IRounds.start).witnesses ∧ b.Holds S σ := by
  obtain ⟨J, hJ⟩ := run_witnessed_any S closer slice P hA hD
  refine ⟨J, fun k j hj hk => ?_⟩
  obtain ⟨m, hm, hH⟩ := hJ j hj
  exact ⟨m, searchIStages_of_round S slice (refSchedule closer) P.run _ _
    (List.mem_range.mpr (Nat.lt_succ_of_le hk)) hm rfl, hH⟩

/-- **N5 with no premise on the log** (E11's run step): as `run_stream_stop_valid`, the leaf's log
empty or not. -/
theorem run_stream_stop_any (closer : List Atom → Option Comb) (slice : Nat) (P : Refining α)
    (hG : ∀ n, Simulates.Good [] (P.run n Supply.root))
    (ht : ∀ n, TermTyping.Typed S (P.run n Supply.root)) {n : Nat}
    {σ : Valuation} {A d : Nat} (hA : ∀ m, n ≤ m → BBranching S (P.run m Supply.root) A)
    {b : Branch} {v : α} (hD : JDerivation S (P.run n Supply.root) σ d b v) :
    ∃ J, ∀ k, J ≤ k →
      let R := searchIStages S slice (refSchedule closer) true P.run (List.range (k + 1))
        IRounds.start
      (∃ j m, J ≤ j ∧ j ≤ k ∧ (j, 2 ^ j, ⟨⟨v, b⟩, .witnessed m⟩) ∈ R.witnesses) ∨
      (R.last.exhaustive = true ∧ ∀ w : β, Instance σ v w →
        ∃ c ∈ R.last.candidates, c.answer.branch.Holds S σ ∧ Instance σ c.answer.value w ∧
          ∃ m, c.label = .witnessed m) := by
  obtain ⟨J, hJ⟩ := run_witnessed_any S closer slice P hA hD
  refine ⟨J, fun k hk => ?_⟩
  obtain ⟨m, hm, -⟩ := hJ J (Nat.le_refl _)
  rcases searchIStages_of_round_stop S slice (refSchedule closer) P.run (List.range (k + 1))
      IRounds.start (List.mem_range.mpr (Nat.lt_succ_of_le hk)) hm rfl with h | hx
  · exact .inl ⟨J, m, Nat.le_refl _, hk, h⟩
  · refine .inr ⟨hx, fun w hI => ?_⟩
    obtain ⟨j₀, -, hl⟩ := searchIStages_last S slice (refSchedule closer) true P.run
      (List.range (k + 1)) IRounds.start (List.ne_nil_of_mem (List.mem_range.mpr (Nat.zero_lt_succ k)))
    have hx' := hx
    rw [hl] at hx' ⊢
    let M := max n (2 ^ j₀)
    have hD' := hD.refine S P (Nat.le_max_left n (2 ^ j₀))
    have hH := hD'.1.holds_end
    have hV := JPath.valid_end S hD'.1
    have hsol : BranchTerm.semA σ (P.run M Supply.root) = .value w :=
      branch_sound (hG M) hV hD'.2 hH hI
    have hxe := hx'
    simp only [roundI, refSchedule, PSearchResult.exhaustive, Flags.exhaustive, Bool.and_eq_true,
      Bool.not_eq_true', List.isEmpty_iff] at hxe
    obtain ⟨⟨⟨hnc, hbc⟩, _⟩, href⟩ := hxe
    obtain ⟨c, hc, hcH, hcI⟩ := searchP_covers_later S (refSolverC closer j₀) slice P
      (Nat.le_max_right n (2 ^ j₀)) (2 ^ j₀) (2 ^ j₀) (hG M) (ht M) hnc hbc href hH.coherent
      hH.wellTyped hsol
    exact ⟨c, hc, hcH, hcI, searchP_exhaustive hx' c hc⟩

end Run

/-! ## E13: the certificate for a stream entry (S4 Q4) -/

section Cert

variable {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [Simulates α β]
  [TermTyping α β] [BranchTerm α β] (S : TypingCtx)

/-- A witnessed leaf with an empty log carries the empty model. -/
theorem witnessed_empty_model {solver : List Atom → Verdict} {credit : Nat} {b : Branch}
    {m : List Int} (hlab : leafLabel S solver credit b = some (.witnessed m))
    (he : b.log.isEmpty = true) : m = [] := by
  unfold leafLabel at hlab
  rw [ite_eq_left he] at hlab
  cases hlab; rfl

/-- **E13.** Every entry `(j, n, c)` of the witness stream of a good, typed program, labelled
`witnessed m`: **one** valuation holds for the candidate's branch, gives its value an instance
`v` that is the program's joint meaning at fuel `n`, and certifies `m` on the log's columns
(`ModelCert`). The non-empty log through `searchP_witnessed_model`; the empty log directly, with
`m = []` and no column to certify. -/
theorem searchIStages_cert (slice : Nat) (sch : ISchedule) (stop : Bool) (P : Program α)
    (hG : ∀ n, Simulates.Good [] (P n Supply.root)) (ht : ∀ n, TermTyping.Typed S (P n Supply.root))
    (js : List Nat) {j n : Nat} {c : Candidate α} {m : List Int}
    (h : (j, n, c) ∈ (searchIStages S slice sch stop P js IRounds.start).witnesses)
    (hl : c.label = .witnessed m) :
    ∃ (σ : Valuation) (v : β), c.answer.branch.Holds S σ ∧ Instance σ c.answer.value v ∧
      BranchTerm.semA σ (P n Supply.root) = .value v ∧ ModelCert σ c.answer.branch.log.cols m ∧
      (c.answer.branch.log.isEmpty = true → m = []) := by
  rcases searchIStages_witness S slice sch stop P js IRounds.start h with h | ⟨_, hf, hc, _⟩
  · cases h
  · subst hf
    obtain ⟨k, _, hlab⟩ := mem_searchP hc
    rw [hl] at hlab
    cases he : c.answer.branch.log.isEmpty with
    | false =>
      obtain ⟨σ, v, hH, hI, hM⟩ := searchP_witnessed_model _ (hG _) (ht _) hc hl he
      exact ⟨σ, v, hH, hI, searchP_sound _ (hG _) (ht _) hc hH hI, hM, fun h => nomatch h⟩
    | true =>
      have hm := witnessed_empty_model S hlab he
      subst hm
      obtain ⟨σ, v, hH, hI⟩ := searchP_witnessed _ (hG _) (ht _) hc hl
      have hnil : c.answer.branch.log.cols = [] := by
        cases hc' : c.answer.branch.log with
        | nil => rfl
        | cons _ _ => rw [hc'] at he; cases he
      refine ⟨σ, v, hH, hI, searchP_sound _ (hG _) (ht _) hc hH hI, ?_, fun _ => rfl⟩
      rw [hnil]
      unfold ModelCert NatAt
      exact And.intro (fun _ h => nomatch h) (fun _ h => absurd h (Nat.not_lt_zero _))

end Cert

/-! ## Axioms (pinned) -/

/-- info: 'KicsLean.holds_store_model' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms holds_store_model
/-- info: 'KicsLean.Linear.exactStore_of_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Linear.exactStore_of_valid
/-- info: 'KicsLean.run_witnessed_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms run_witnessed_valid
/-- info: 'KicsLean.run_stream_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms run_stream_valid
/-- info: 'KicsLean.run_stream_stop_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms run_stream_stop_valid
/-- info: 'KicsLean.run_witnessed_any' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms run_witnessed_any
/-- info: 'KicsLean.run_stream_any' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms run_stream_any
/-- info: 'KicsLean.run_stream_stop_any' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms run_stream_stop_any
/-- info: 'KicsLean.searchIStages_cert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms searchIStages_cert

end KicsLean
