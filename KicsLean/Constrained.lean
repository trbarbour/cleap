import KicsLean.Solver
import KicsLean.Accumulated
import KicsLean.SearchSound
theorem CleapLibraryModule.KicsLean.Constrained.runtime : True := trivial

/-!
# Constrained queries: atoms on a query's answers (step C1, C1.4)

doc/TASK-C1.md K9–K13; doc/DESIGN.md D12 (`undecided`), D14, L17.

A **constrained query** is a search result together with linear atoms over some root IDs whose
values are naturals: variable `k` of the atoms is the ID `vars[k]`. Atoms are attached at the
query, on answers (K9); `Constraint.atom` stays a stub until C3.

**The bridge** (`bridge`) classifies every answer with the checked driver (`solve`) on the
answer's store: the atoms, `x ≥ 0` for every variable (naturals as integers, K2), and `x = n`
for every variable that the answer's map fixes to the numeral `n`.

* every leaf closed: the answer is **dropped** (it has no instance that satisfies the atoms);
* a checked model of the store that also passes the joint checks (the model's numerals added to
  the answer's map by checked bindings): kept, **witnessed** (`witnessed_sound`);
* a checked model of the store only: kept, **store model** (D36). The store is a relaxation of the map,
  so a store model may have no solution (REVIEW-39-53 §2);
* otherwise: kept, **unresolved**.

The result's `undecided` flag is set when some kept answer is not witnessed (D12's first
producer).

**Coverage with atoms** (K10): `CoversC vars Γ as v` asks for one coherent `σ` that satisfies a
reported answer's map, gives its value the value `v`, gives every variable a natural, and
satisfies the atoms. The bridge drops only answers with no such `σ`, whatever the solver does
(`coversC_bridge_iff`). So exhaustive coverage carries over from the search
(`Refining.bridge_complete`).
-/

namespace KicsLean.Linear

open KicsLean

/-! ## What an answer's map fixes -/

/-- The first decision the map records for `i`. -/
def lookupDec (i : ID) : DecisionMap → Option Decision
  | [] => none
  | (j, d) :: D => if j = i then some d else lookupDec i D

theorem lookupDec_sound {σ : Valuation} {i : ID} {d : Decision} :
    ∀ D : DecisionMap, (σ ⊨ D) → lookupDec i D = some d → d.holds σ i = true
  | [], _, h => by cases h
  | (j, d') :: D, hD, h => by
    simp only [lookupDec] at h
    split at h
    · rename_i hj
      subst hj
      simp only [Option.some.injEq] at h
      subst h
      exact hD _ List.mem_cons_self
    · exact lookupDec_sound D (fun e he => hD e (List.mem_cons_of_mem _ he)) h

/-- The numeral that the map fixes for `i`, following `succ` and alias entries at most `d` steps. -/
def numeral (D : DecisionMap) : Nat → ID → Option Nat
  | 0, _ => none
  | d + 1, i =>
    match lookupDec i D with
    | some (.ctor k a) =>
      if k = 0 ∧ a = 0 then some 0
      else if k = 1 ∧ a = 1 then (numeral D d (.arg 0 i)).map (· + 1)
      else none
    | some (.alias j) => numeral D d j
    | none => none

theorem numeral_sound {σ : Valuation} (hσ : Coherent σ) {D : DecisionMap} (hD : σ ⊨ D) :
    ∀ (d : Nat) (i : ID) (n : Nat), numeral D d i = some n → N.L.decode (σ i) = some n
  | 0, _, _, h => by cases h
  | d + 1, i, n, h => by
    simp only [numeral] at h
    split at h
    · rename_i k a hl
      have hc : (σ i).ctorIs k a = true := lookupDec_sound D hD hl
      obtain ⟨as, hi, hlen⟩ := GTerm.ctorIs_iff.mp hc
      split at h
      · rename_i hka
        obtain ⟨rfl, rfl⟩ := hka
        simp only [Option.some.injEq] at h
        subst h
        cases as with
        | nil => rw [hi]; rfl
        | cons _ _ => cases hlen
      · split at h
        · rename_i _ hka
          obtain ⟨rfl, rfl⟩ := hka
          cases hm : numeral D d (.arg 0 i) with
          | none => rw [hm] at h; cases h
          | some m =>
            rw [hm] at h
            simp only [Option.map_some, Option.some.injEq] at h
            subst h
            match as, hlen with
            | [g], _ =>
              have hg : g = σ (.arg 0 i) := by
                have := hσ i 0 (by rw [hi]; exact Nat.zero_lt_one)
                simp only [hi, GTerm.args_app] at this
                exact this
              rw [hi]
              show (N.L.decode g).map (· + 1) = some (m + 1)
              rw [hg, numeral_sound hσ hD d _ m hm]
              rfl
        · cases h
    · rename_i j hl
      have hc : decide (σ i = σ j) = true := lookupDec_sound D hD hl
      rw [of_decide_eq_true hc]
      exact numeral_sound hσ hD d j n h
    · cases h

/-! ## The store of an answer -/

/-- The environment of a valuation: variable `k` is the natural value of `vars[k]`. -/
def envAt (σ : Valuation) (vars : List ID) (k : Nat) : Int :=
  (((nth vars k).bind fun i => N.L.decode (σ i)).getD 0 : Nat)

/-- Every variable's ID has a natural value. -/
def NatAt (σ : Valuation) (vars : List ID) : Prop :=
  ∀ i ∈ vars, (N.L.decode (σ i)).isSome = true

/-- `x_k ≥ 0`, written `0 - x_k ≤ 0`. -/
def nonneg (k : Nat) : Atom := .le ((Lin.const' 0).sub (Lin.var k))

/-- `x_k = n`, when the map fixes the numeral. -/
def fixedAtoms (D : DecisionMap) (k : Nat) (i : ID) : List Atom :=
  match numeral D D.length i with
  | some n => [.eq ((Lin.var k).sub (Lin.const' n))]
  | none => []

/-- The atoms on the variables `k, k + 1, …` with IDs `is`. -/
def varAtoms (D : DecisionMap) : Nat → List ID → List Atom
  | _, [] => []
  | k, i :: is => nonneg k :: fixedAtoms D k i ++ varAtoms D (k + 1) is

/-- The store the solver gets for an answer with map `D`. -/
def storeOf (vars : List ID) (Γ : List Atom) (D : DecisionMap) : List Atom :=
  Γ ++ varAtoms D 0 vars

theorem models_append {ρ : Nat → Int} {Γ Δ : List Atom} :
    Models ρ (Γ ++ Δ) ↔ Models ρ Γ ∧ Models ρ Δ := by
  constructor
  · intro h
    exact ⟨fun a ha => h a (List.mem_append_left _ ha), fun a ha => h a (List.mem_append_right _ ha)⟩
  · rintro ⟨h1, h2⟩ a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact h1 a ha
    · exact h2 a ha

theorem varAtoms_models {σ : Valuation} (hσ : Coherent σ) {D : DecisionMap} (hD : σ ⊨ D)
    (ρ : Nat → Int) :
    ∀ (is : List ID) (k : Nat),
      (∀ (j : Nat) (i : ID), nth is j = some i →
        ∃ n, N.L.decode (σ i) = some n ∧ ρ (k + j) = (n : Int)) →
      Models ρ (varAtoms D k is)
  | [], _, _ => Models.nil ρ
  | i :: is, k, h => by
    obtain ⟨n, hn, hρ⟩ := h 0 i rfl
    simp only [Nat.add_zero] at hρ
    refine Models.cons.mpr ⟨?_, models_append.mpr ⟨?_, ?_⟩⟩
    · show ((Lin.const' 0).sub (Lin.var k)).eval ρ ≤ 0
      rw [Lin.eval_sub, Lin.eval_const', Lin.eval_var, hρ]
      omega
    · simp only [fixedAtoms]
      split
      · rename_i m hm
        refine Models.singleton.mpr ?_
        show ((Lin.var k).sub (Lin.const' m)).eval ρ = 0
        rw [Lin.eval_sub, Lin.eval_const', Lin.eval_var, hρ]
        have := numeral_sound hσ hD _ _ _ hm
        rw [hn] at this
        cases this
        omega
      · exact Models.nil ρ
    · refine varAtoms_models hσ hD ρ is (k + 1) fun j i' hj => ?_
      obtain ⟨n', hn', hρ'⟩ := h (j + 1) i' hj
      exact ⟨n', hn', by rw [← hρ']; congr 1; omega⟩

/-- **The environment of a constrained instance models its answer's store.** -/
theorem envAt_models_store {σ : Valuation} (hσ : Coherent σ) {D : DecisionMap} (hD : σ ⊨ D)
    {vars : List ID} (hN : NatAt σ vars) {Γ : List Atom} (hΓ : Models (envAt σ vars) Γ) :
    Models (envAt σ vars) (storeOf vars Γ D) := by
  refine models_append.mpr ⟨hΓ, varAtoms_models hσ hD _ vars 0 fun j i hj => ?_⟩
  have hi : i ∈ vars := mem_of_nth hj
  cases hd : N.L.decode (σ i) with
  | none => have := hN i hi; rw [hd] at this; cases this
  | some n =>
    refine ⟨n, rfl, ?_⟩
    simp only [envAt, Nat.zero_add, hj, Option.bind_some, hd, Option.getD_some]

/-! ## Joint witnesses

A model of the answer's store is only a store model: the store is a relaxation of the answer's map
(it keeps numerals the map fixes, not the relation between open variables), so a store model need
not come from any valuation (REVIEW-39-53 §2: `positive` with `x = 0`). An answer is
**witnessed** when the model's numerals can be added to the answer's map by checked bindings
(`bindingTest`), the program still has a value under the refined map, and the refined map fixes
every variable to the model's number. Every check is computed; `witnessed_sound` proves that a
witnessed answer has a constrained instance. -/

/-- Bindings that fix `i` to the numeral `n`. -/
def numBinds (i : ID) : Nat → Binds
  | 0 => [(i, .ctor 0 0)]
  | n + 1 => (i, .ctor 1 1) :: numBinds (.arg 0 i) n

/-- Bindings that fix every variable to the model's number; `none` on a negative entry. -/
def pinBinds : List ID → List Int → Option Binds
  | [], _ => some []
  | i :: is, m => if 0 ≤ m.headD 0 then (pinBinds is m.tail).map (numBinds i (m.headD 0).toNat ++ ·)
    else none

/-- The answer's map refined by the model's numerals, if the bindings are well-scoped and
consistent. -/
def lift (D : DecisionMap) (vars : List ID) (m : List Int) : Option DecisionMap :=
  match pinBinds vars m with
  | none => none
  | some bs => match D.bindingTest bs with
    | .success D' => some D'
    | _ => none

/-- The refined map fixes every variable to the model's number, and the model has no entries
beyond the variables. -/
def fixesAll (D' : DecisionMap) (vars : List ID) (m : List Int) : Bool :=
  decide (m.length ≤ vars.length) &&
    (List.range vars.length).all fun k => match nth vars k with
      | some i => match numeral D' D'.length i with
        | some n => decide ((n : Int) = nthD m k 0)
        | none => false
      | none => false

/-- The program term still has a value under the refined map. -/
def hasValue {α : Type} [Normalize α] (D' : DecisionMap) (t : α) : Bool :=
  match Normalize.probe D' t with
  | .value _ => true
  | _ => false

theorem lift_spec {D D' : DecisionMap} {vars : List ID} {m : List Int}
    (h : lift D vars m = some D') : ∃ bs, D.BindsWS' bs ∧ D.addBinds bs = some D' := by
  simp only [lift] at h
  split at h
  · cases h
  · rename_i bs _
    split at h
    · rename_i D₁ h₁
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨bs, DecisionMap.bindingTestFrom_success bs D D₁ 0 h₁⟩
    · cases h

theorem nthD_of_length_le {m : List Int} {k : Nat} (h : m.length ≤ k) : nthD m k 0 = 0 := by
  simp only [nthD, nth_eq, List.getElem?_eq_none_iff.mpr h, Option.getD_none]

/-- **A refined map that fixes every variable determines the environment**: under any coherent
valuation that satisfies it, the environment is the model's. -/
theorem fixesAll_env {σ : Valuation} (hσ : Coherent σ) {D' : DecisionMap} (hD : σ ⊨ D')
    {vars : List ID} {m : List Int} (h : fixesAll D' vars m = true) :
    NatAt σ vars ∧ envAt σ vars = envOf m := by
  simp only [fixesAll, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨hlen, hall⟩ := h
  have key : ∀ k i, nth vars k = some i → ∃ n, N.L.decode (σ i) = some n ∧ (n : Int) = nthD m k 0 := by
    intro k i hk
    have hlt : k < vars.length := (List.getElem?_eq_some_iff.mp (nth_eq vars k ▸ hk)).1
    have := hall k hlt
    rw [hk] at this
    simp only at this
    cases hn : numeral D' D'.length i with
    | none => rw [hn] at this; cases this
    | some n =>
      rw [hn] at this
      exact ⟨n, numeral_sound hσ hD _ _ _ hn, of_decide_eq_true this⟩
  constructor
  · intro i hi
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hi
    rw [← nth_eq] at hk
    obtain ⟨n, hn, _⟩ := key k i hk
    rw [hn]; rfl
  · funext k
    cases hk : nth vars k with
    | none =>
      have hge : vars.length ≤ k := List.getElem?_eq_none_iff.mp (nth_eq vars k ▸ hk)
      simp only [envAt, hk, Option.bind_none, Option.getD_none, envOf]
      rw [nthD_of_length_le (Nat.le_trans hlen hge)]
      rfl
    | some i =>
      obtain ⟨n, hn, hm⟩ := key k i hk
      simp only [envAt, hk, Option.bind_some, hn, Option.getD_some, envOf]
      exact hm

/-! ## The bridge -/

/-- How a kept answer is labelled. -/
inductive Label where
  /-- A checked joint witness: the model `m` and the refined map `D'` (`witnessed_sound`). -/
  | witnessed (m : List Int) (D' : DecisionMap)
  /-- A model of the relaxed store only: not evidence that the answer has a solution. -/
  | storeModel (m : List Int)
  | unresolved
  deriving Repr

def Label.isWitnessed : Label → Bool
  | .witnessed _ _ => true
  | _ => false

/-- The store model a label carries, if any. -/
def Label.storeModel? : Label → Option (List Int)
  | .witnessed m _ => some m
  | .storeModel m => some m
  | .unresolved => none

/-- A kept answer and its label. -/
structure CAnswer (α : Type) where
  answer : Answer α
  label : Label

/-- The result of a constrained query, with the variables and atoms it was run with. -/
structure CResult (α : Type) where
  vars : List ID
  atoms : List Atom
  answers : List (CAnswer α)
  flags : Flags

/-- The answers without labels. -/
def CResult.plain {α : Type} (r : CResult α) : List (Answer α) := r.answers.map (·.answer)

def Leaf.modelOf : Leaf → Option (List Int)
  | .model m _ => some m
  | _ => none

/-- Label a store model: witnessed when the joint checks pass, otherwise a store model. -/
def labelModel {α : Type} [Normalize α] (vars : List ID) (t : α) (D : DecisionMap) (m : List Int) :
    Label :=
  match lift D vars m with
  | some D' => if hasValue D' t && fixesAll D' vars m then .witnessed m D' else .storeModel m
  | none => .storeModel m

/-- Classify one answer: `none` drops it. `t` is the program term the answers came from (at the
search's largest fuel), used for the witness check. -/
def classify {α : Type} [Normalize α] (solver : List Atom → Verdict) (fuel : Nat) (vars : List ID)
    (Γ : List Atom) (t : α) (a : Answer α) : Option (CAnswer α) :=
  let ls := solve solver fuel (storeOf vars Γ a.map)
  if ls.all Leaf.isClosed then none
  else match ls.findSome? Leaf.modelOf with
    | some m => some ⟨a, labelModel vars t a.map m⟩
    | none => some ⟨a, .unresolved⟩

/-- **The bridge.** `undecided` is set exactly when some kept answer is not witnessed (K11). -/
def bridge {α : Type} [Normalize α] (solver : List Atom → Verdict) (fuel : Nat) (vars : List ID)
    (Γ : List Atom) (t : α) (r : SearchResult α) : CResult α :=
  let as := r.answers.filterMap (classify solver fuel vars Γ t)
  ⟨vars, Γ, as, { r.flags with undecided := r.flags.undecided || as.any (!·.label.isWitnessed) }⟩

/-- **K10.** Coverage with atoms. -/
def CoversC {α β : Type} [Semantics α β] (vars : List ID) (Γ : List Atom) (as : List (Answer α))
    (v : β) : Prop :=
  ∃ a ∈ as, ∃ σ, Coherent σ ∧ (σ ⊨ a.map) ∧ Instance σ a.value v ∧ NatAt σ vars ∧
    Models (envAt σ vars) Γ

section Laws

variable {α : Type} [Normalize α] (solver : List Atom → Verdict) (fuel : Nat) (vars : List ID)
  (Γ : List Atom) (t : α)

theorem classify_answer {a : Answer α} {c : CAnswer α} (h : classify solver fuel vars Γ t a = some c) :
    c.answer = a := by
  simp only [classify] at h
  split at h
  · cases h
  · split at h <;> (simp only [Option.some.injEq] at h; subst h; rfl)

theorem mem_bridge {r : SearchResult α} {c : CAnswer α}
    (hc : c ∈ (bridge solver fuel vars Γ t r).answers) : c.answer ∈ r.answers := by
  obtain ⟨a, ha, hac⟩ := List.mem_filterMap.mp hc
  rw [classify_answer solver fuel vars Γ t hac]; exact ha

/-- **Classification drops nothing that has a constrained instance**, for every solver and fuel. -/
theorem classify_keeps {a : Answer α} {σ : Valuation}
    (hσ : Coherent σ) (hD : σ ⊨ a.map) (hN : NatAt σ vars) (hΓ : Models (envAt σ vars) Γ) :
    ∃ c, classify solver fuel vars Γ t a = some c := by
  have hmod := envAt_models_store hσ hD hN hΓ
  cases hc : classify solver fuel vars Γ t a with
  | none =>
    simp only [classify] at hc
    split at hc
    · rename_i hall
      exact absurd hmod (solve_all_closed solver hall _)
    · split at hc <;> cases hc
  | some c => exact ⟨c, rfl⟩

/-- **The bridge drops nothing that has a constrained instance**, for every solver and fuel. -/
theorem bridge_keeps {r : SearchResult α} {a : Answer α} (ha : a ∈ r.answers) {σ : Valuation}
    (hσ : Coherent σ) (hD : σ ⊨ a.map) (hN : NatAt σ vars) (hΓ : Models (envAt σ vars) Γ) :
    ∃ c ∈ (bridge solver fuel vars Γ t r).answers, c.answer = a := by
  obtain ⟨c, hc⟩ := classify_keeps solver fuel vars Γ t hσ hD hN hΓ
  exact ⟨c, List.mem_filterMap.mpr ⟨a, ha, hc⟩, classify_answer solver fuel vars Γ t hc⟩

/-- **T9, soundness and exactness of coverage.** The bridge's coverage with atoms is the search's,
for every solver and every solver fuel. -/
theorem coversC_bridge_iff {β : Type} [Semantics α β] (r : SearchResult α) (v : β) :
    CoversC vars Γ (bridge solver fuel vars Γ t r).plain v ↔ CoversC vars Γ r.answers v := by
  constructor
  · rintro ⟨a, ha, σ, h⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    exact ⟨c.answer, mem_bridge solver fuel vars Γ t hc, σ, h⟩
  · rintro ⟨a, ha, σ, hσ, hD, hI, hN, hΓ⟩
    obtain ⟨c, hc, rfl⟩ := bridge_keeps solver fuel vars Γ t ha hσ hD hN hΓ
    exact ⟨c.answer, List.mem_map.mpr ⟨c, hc, rfl⟩, σ, hσ, hD, hI, hN, hΓ⟩

theorem findSome_modelOf : ∀ (ls : List Leaf) {m : List Int}, ls.findSome? Leaf.modelOf = some m →
    ∃ Δ, Leaf.model m Δ ∈ ls
  | [], _, h => by cases h
  | l :: ls, m, h => by
    cases l with
    | model m' Δ =>
      simp only [List.findSome?_cons, Leaf.modelOf, Option.some.injEq] at h
      subst h; exact ⟨Δ, List.mem_cons_self⟩
    | closed =>
      simp only [List.findSome?_cons, Leaf.modelOf] at h
      obtain ⟨Δ, hΔ⟩ := findSome_modelOf ls h
      exact ⟨Δ, List.mem_cons_of_mem _ hΔ⟩
    | unresolved _ =>
      simp only [List.findSome?_cons, Leaf.modelOf] at h
      obtain ⟨Δ, hΔ⟩ := findSome_modelOf ls h
      exact ⟨Δ, List.mem_cons_of_mem _ hΔ⟩

theorem labelModel_storeModel (D : DecisionMap) (m : List Int) :
    (labelModel vars t D m).storeModel? = some m := by
  simp only [labelModel]
  split
  · split <;> rfl
  · rfl

/-- The classification of an answer with a store model: the model's checked store, and the label
computed from it. -/
theorem classify_model' {a : Answer α} {c : CAnswer α} (hac : classify solver fuel vars Γ t a = some c)
    {m : List Int} (hl : c.label.storeModel? = some m) :
    c.answer = a ∧ Models (envOf m) (storeOf vars Γ a.map) ∧ c.label = labelModel vars t a.map m := by
  simp only [classify] at hac
  split at hac
  · cases hac
  · split at hac
    · rename_i m' hm
      simp only [Option.some.injEq] at hac
      subst hac
      have hmm : m' = m := by
        have := labelModel_storeModel vars t a.map m'
        rw [hl] at this; cases this; rfl
      subst hmm
      obtain ⟨Δ, hΔ⟩ := findSome_modelOf _ hm
      exact ⟨rfl, solve_model_sound solver fuel _ _ Δ hΔ, rfl⟩
    · simp only [Option.some.injEq] at hac; subst hac; cases hl

/-- The classification of a kept answer with a store model: the model's checked store, and the
label computed from it. -/
theorem classify_model {r : SearchResult α} {c : CAnswer α}
    (hc : c ∈ (bridge solver fuel vars Γ t r).answers) {m : List Int}
    (hl : c.label.storeModel? = some m) :
    c.answer ∈ r.answers ∧ Models (envOf m) (storeOf vars Γ c.answer.map) ∧
      c.label = labelModel vars t c.answer.map m := by
  obtain ⟨a, ha, hac⟩ := List.mem_filterMap.mp hc
  obtain ⟨rfl, h2, h3⟩ := classify_model' solver fuel vars Γ t hac hl
  exact ⟨ha, h2, h3⟩

/-- **A store model is checked against the relaxed store** (both labels). It is not evidence of a
solution; `witnessed_sound` is. -/
theorem storeModel_models {r : SearchResult α} {c : CAnswer α} {m : List Int}
    (hc : c ∈ (bridge solver fuel vars Γ t r).answers) (hl : c.label.storeModel? = some m) :
    Models (envOf m) (storeOf vars Γ c.answer.map) :=
  (classify_model solver fuel vars Γ t hc hl).2.1

/-- **K11.** An exhaustive bridge result has an exhaustive search under it and only witnessed
answers. -/
theorem bridge_exhaustive {r : SearchResult α}
    (h : (bridge solver fuel vars Γ t r).flags.exhaustive = true) :
    r.flags.exhaustive = true ∧ ∀ c ∈ (bridge solver fuel vars Γ t r).answers, c.label.isWitnessed = true := by
  simp only [bridge, Flags.exhaustive, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    List.any_eq_false] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  refine ⟨by simp [Flags.exhaustive, h1, h2, h3], fun c hc => ?_⟩
  have := h4 c hc
  simpa using this

/-- **T12, generically.** At solver fuel 0 every answer is kept, unresolved. -/
theorem bridge_fuel0 (r : SearchResult α) :
    (bridge solver 0 vars Γ t r).answers = r.answers.map fun a => ⟨a, .unresolved⟩ := by
  simp only [bridge]
  induction r.answers with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filterMap_cons, List.map_cons]
    rw [← ih]
    rfl

end Laws

/-! ## Witnessed answers have constrained instances -/

theorem le_of_mem_rounds {k n : Nat} (h : n ∈ rounds k) : n ≤ k := by
  unfold rounds at h
  split at h
  · rename_i hk
    rw [List.mem_singleton] at h; omega
  · rename_i hk
    have hpow : ∀ j, j ∈ List.range (Nat.log2 k + 1) → 2 ^ j ≤ k := by
      intro j hj
      rw [List.mem_range] at hj
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.log2_self_le hk)
    simp only at h
    split at h
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
      exact hpow j hj
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
        exact hpow j hj
      · rw [List.mem_singleton] at h; omega

section Witness

variable {α β : Type} [Normalize α] [Semantics α β] [Agrees α β] [Completes α β] [ApproxOrder α]
  [LawfulProbe α]

/-- Every reported answer's map gives the program at the search's largest fuel its value. -/
theorem Refining.search_eval_top (P : Refining α) (k budget : Nat) :
    ∀ a ∈ (P.search k budget).answers, eval a.map (P.run k Supply.root) = .value a.value := by
  intro a ha
  rcases searchRounds_mem true P.run budget (rounds k) ⟨[], Flags.none, []⟩ a ha with h | ⟨n, hn, h⟩
  · cases h
  · have h1 := searchAt_sound P.run n budget a h
    rw [eval_value_iff] at h1 ⊢
    exact Refining.probe_value_mono P (le_of_mem_rounds hn) _ _ h1

/-- **A witnessed classification has a constrained instance**, for an answer of a good refining
program's search. -/
theorem Refining.classify_witnessed (P : Refining α) (hG : ∀ n, Completes.Good (P.run n Supply.root))
    (k budget : Nat) (solver : List Atom → Verdict) (fuel : Nat) (vars : List ID) (Γ : List Atom)
    {a : Answer α} (ha : a ∈ (P.search k budget).answers) {c : CAnswer α}
    (hac : classify solver fuel vars Γ (P.run k Supply.root) a = some c)
    {m : List Int} {D' : DecisionMap} (hl : c.label = .witnessed m D') :
    ∃ v : β, CoversC vars Γ [c.answer] v := by
  have hsm : c.label.storeModel? = some m := by rw [hl]; rfl
  obtain ⟨hca, hmod, hlab⟩ := classify_model' solver fuel vars Γ _ hac hsm
  subst hca
  have hws := Refining.search_wellScoped P hG k budget _ ha
  simp only [labelModel] at hlab
  split at hlab
  · rename_i D₁ hlift
    split at hlab
    · rename_i hchk
      rw [hl] at hlab
      cases hlab
      simp only [Bool.and_eq_true] at hchk
      obtain ⟨hval, hfix⟩ := hchk
      obtain ⟨bs, hbs, hadd⟩ := lift_spec hlift
      have hws' := DecisionMap.addBinds_wellScoped hws hbs hadd
      simp only [hasValue] at hval
      split at hval
      · rename_i a' hp
        obtain ⟨σ, v, hσ, hsD, hI⟩ := Completes.has_instance (hG k) hws' hp
        have hsat := (DecisionMap.addBinds_sat_iff hws hbs hadd hσ).mp hsD
        have hgood := Completes.good_scoped (hG k)
        have e1 := Agrees.agree hws' hσ hsD hgood ((eval_value_iff _ _ _).mpr hp)
        have e2 := Agrees.agree hws hσ hsat.1 hgood (Refining.search_eval_top P k budget _ ha)
        have hI' : Instance σ c.answer.value v := by
          show Semantics.sem σ c.answer.value = _
          rw [← e2, e1]; exact hI
        obtain ⟨hN, henv⟩ := fixesAll_env hσ hsD hfix
        refine ⟨v, c.answer, List.mem_singleton_self _, σ, hσ, hsat.1, hI', hN, ?_⟩
        rw [henv]
        exact (models_append.mp hmod).1
      · cases hval
    · rw [hl] at hlab; cases hlab
  · rw [hl] at hlab; cases hlab

/-- **Witnessed answers have constrained instances.** For a good refining program, every answer
that the bridge labels witnessed has an instance under one coherent valuation that satisfies its
map, gives every variable a natural and satisfies the atoms. -/
theorem Refining.witnessed_sound (P : Refining α) (hG : ∀ n, Completes.Good (P.run n Supply.root))
    (k budget : Nat) (solver : List Atom → Verdict) (fuel : Nat) (vars : List ID) (Γ : List Atom)
    {c : CAnswer α}
    (hc : c ∈ (bridge solver fuel vars Γ (P.run k Supply.root) (P.search k budget)).answers)
    {m : List Int} {D' : DecisionMap} (hl : c.label = .witnessed m D') :
    ∃ v : β, CoversC vars Γ [c.answer] v := by
  obtain ⟨a, ha, hac⟩ := List.mem_filterMap.mp hc
  exact Refining.classify_witnessed P hG k budget solver fuel vars Γ ha hac hl

/-- **R2 (TASK-C1b).** An exhaustive constrained result has only witnessed answers, and each of
them has an instance under one valuation that satisfies its map and the atoms. -/
theorem Refining.bridge_exhaustive' (P : Refining α) (hG : ∀ n, Completes.Good (P.run n Supply.root))
    (k budget : Nat) (solver : List Atom → Verdict) (fuel : Nat) (vars : List ID) (Γ : List Atom)
    (h : (bridge solver fuel vars Γ (P.run k Supply.root) (P.search k budget)).flags.exhaustive = true) :
    ∀ c ∈ (bridge solver fuel vars Γ (P.run k Supply.root) (P.search k budget)).answers,
      c.label.isWitnessed = true ∧ ∃ v : β, CoversC vars Γ [c.answer] v := by
  intro c hc
  have hw := (bridge_exhaustive solver fuel vars Γ _ h).2 c hc
  refine ⟨hw, ?_⟩
  cases hl : c.label with
  | witnessed m D' => exact Refining.witnessed_sound P hG k budget solver fuel vars Γ hc hl
  | storeModel m => rw [hl] at hw; cases hw
  | unresolved => rw [hl] at hw; cases hw

end Witness

/-! ## Exhaustive coverage carries over -/

section Complete

variable {α β : Type} [Normalize α] [Semantics α β] [Agrees α β] [Completes α β] [ApproxOrder α]
  [LawfulProbe α]

/-- **Completeness with atoms.** If the search reports exhaustive, then from some fuel on every
coherent `σ` that gives the program the value `v`, gives the variables naturals and satisfies the
atoms is a constrained instance of a kept answer, for every solver and solver fuel. -/
theorem Refining.bridge_complete (P : Refining α) (hG : ∀ n, Completes.Good (P.run n Supply.root))
    (k budget : Nat) (hex : (P.search k budget).flags.exhaustive = true)
    (solver : List Atom → Verdict) (fuel : Nat) (vars : List ID) (Γ : List Atom) :
    ∃ n, ∀ m, n ≤ m → ∀ (σ : Valuation) (v : β), Coherent σ →
      Semantics.sem σ (P.run m Supply.root) = .value v → NatAt σ vars →
      Models (envAt σ vars) Γ →
      CoversC vars Γ (bridge solver fuel vars Γ (P.run k Supply.root) (P.search k budget)).plain v := by
  obtain ⟨n, _, hn⟩ := Refining.search_complete P hG k budget hex
  refine ⟨n, fun m hm σ v hσ hv hN hΓ => ?_⟩
  obtain ⟨a, ha, hD, hI⟩ := hn m hm σ v hσ hv
  exact (coversC_bridge_iff solver fuel vars Γ (P.run k Supply.root) _ v).mpr ⟨a, ha, σ, hσ, hD, hI, hN, hΓ⟩

end Complete

/-! ## Axioms (pinned) -/

/-- info: 'KicsLean.Linear.coversC_bridge_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms coversC_bridge_iff
/-- info: 'KicsLean.Linear.storeModel_models' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms storeModel_models
/-- info: 'KicsLean.Linear.Refining.witnessed_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Refining.witnessed_sound
/-- info: 'KicsLean.Linear.Refining.bridge_exhaustive'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Refining.bridge_exhaustive'
/-- info: 'KicsLean.Linear.Refining.bridge_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Refining.bridge_complete
/-- info: 'KicsLean.Linear.bridge_exhaustive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bridge_exhaustive
/-- info: 'KicsLean.Linear.bridge_fuel0' does not depend on any axioms -/
#guard_msgs in #print axioms bridge_fuel0
/-- info: 'KicsLean.Linear.bridge' does not depend on any axioms -/
#guard_msgs in #print axioms bridge

end KicsLean.Linear
