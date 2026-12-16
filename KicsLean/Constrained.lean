import KicsLean.Solver
import KicsLean.Accumulated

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
* a checked model: the answer is kept, **confirmed**, with the model;
* otherwise: kept, **unresolved**, and the result's `undecided` flag is set (D12's first
  producer). An unresolved answer may have no constrained instance at all.

**Coverage with atoms** (K10): `CoversC vars Γ as v` asks for one coherent `σ` that satisfies a
reported answer's map, gives its value the value `v`, gives every variable a natural, and
satisfies the atoms. The bridge drops only answers with no such `σ`, whatever the solver does
(`coversC_bridge_iff`). So exhaustive coverage carries over from the search
(`Refining.bridge_complete`).
-/

namespace KicsLean.Linear

open KicsLean

/-! ## What an answer's map fixes -/

/-- The constructor that the map decides for `i`, if a `ctor` entry for `i` exists. -/
def lookupCtor (i : ID) : DecisionMap → Option (Nat × Nat)
  | [] => none
  | (j, .ctor k a) :: D => if j = i then some (k, a) else lookupCtor i D
  | (_, .alias _) :: D => lookupCtor i D

theorem lookupCtor_sound {σ : Valuation} {i : ID} {k a : Nat} :
    ∀ D : DecisionMap, (σ ⊨ D) → lookupCtor i D = some (k, a) → (σ i).ctorIs k a = true
  | [], _, h => by cases h
  | (j, .ctor k' a') :: D, hD, h => by
    simp only [lookupCtor] at h
    split at h
    · rename_i hj
      subst hj
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hD _ List.mem_cons_self
    · exact lookupCtor_sound D (fun e he => hD e (List.mem_cons_of_mem _ he)) h
  | (_, .alias _) :: D, hD, h =>
    lookupCtor_sound D (fun e he => hD e (List.mem_cons_of_mem _ he)) h

/-- The numeral that the map fixes for `i`, following `succ` entries at most `d` deep. -/
def numeral (D : DecisionMap) : Nat → ID → Option Nat
  | 0, _ => none
  | d + 1, i =>
    match lookupCtor i D with
    | some (k, a) =>
      if k = 0 ∧ a = 0 then some 0
      else if k = 1 ∧ a = 1 then (numeral D d (.arg 0 i)).map (· + 1)
      else none
    | none => none

theorem numeral_sound {σ : Valuation} (hσ : Coherent σ) {D : DecisionMap} (hD : σ ⊨ D) :
    ∀ (d : Nat) (i : ID) (n : Nat), numeral D d i = some n → N.L.decode (σ i) = some n
  | 0, _, _, h => by cases h
  | d + 1, i, n, h => by
    simp only [numeral] at h
    split at h
    · rename_i k a hl
      have hc := lookupCtor_sound D hD hl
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
    · cases h

/-! ## The store of an answer -/

/-- The environment of a valuation: variable `k` is the natural value of `vars[k]`. -/
def envAt (σ : Valuation) (vars : List ID) (k : Nat) : Int :=
  ((vars[k]?.bind fun i => N.L.decode (σ i)).getD 0 : Nat)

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
      (∀ (j : Nat) (i : ID), is[j]? = some i →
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
  have hi : i ∈ vars := List.mem_of_getElem? hj
  cases hd : N.L.decode (σ i) with
  | none => have := hN i hi; rw [hd] at this; cases this
  | some n =>
    refine ⟨n, rfl, ?_⟩
    simp only [envAt, Nat.zero_add, hj, Option.bind_some, hd, Option.getD_some]

/-! ## The bridge -/

/-- How a kept answer is labelled. -/
inductive Label where
  | confirmed (m : List Int)
  | unresolved
  deriving DecidableEq, Repr

def Label.isUnresolved : Label → Bool
  | .unresolved => true
  | _ => false

/-- A kept answer and its label. -/
structure CAnswer (α : Type) where
  answer : Answer α
  label : Label

/-- The result of a constrained query. -/
structure CResult (α : Type) where
  answers : List (CAnswer α)
  flags : Flags

/-- The answers without labels. -/
def CResult.plain {α : Type} (r : CResult α) : List (Answer α) := r.answers.map (·.answer)

def Leaf.modelOf : Leaf → Option (List Int)
  | .model m _ => some m
  | _ => none

/-- Classify one answer: `none` drops it. -/
def classify {α : Type} (solver : List Atom → Verdict) (fuel : Nat) (vars : List ID)
    (Γ : List Atom) (a : Answer α) : Option (CAnswer α) :=
  let ls := solve solver fuel (storeOf vars Γ a.map)
  if ls.all Leaf.isClosed then none
  else match ls.findSome? Leaf.modelOf with
    | some m => some ⟨a, .confirmed m⟩
    | none => some ⟨a, .unresolved⟩

/-- **The bridge.** `undecided` is set exactly when some kept answer is unresolved (K11). -/
def bridge {α : Type} (solver : List Atom → Verdict) (fuel : Nat) (vars : List ID)
    (Γ : List Atom) (r : SearchResult α) : CResult α :=
  let as := r.answers.filterMap (classify solver fuel vars Γ)
  ⟨as, { r.flags with undecided := r.flags.undecided || as.any (·.label.isUnresolved) }⟩

/-- **K10.** Coverage with atoms. -/
def CoversC {α β : Type} [Semantics α β] (vars : List ID) (Γ : List Atom) (as : List (Answer α))
    (v : β) : Prop :=
  ∃ a ∈ as, ∃ σ, Coherent σ ∧ (σ ⊨ a.map) ∧ Instance σ a.value v ∧ NatAt σ vars ∧
    Models (envAt σ vars) Γ

section Laws

variable {α : Type} (solver : List Atom → Verdict) (fuel : Nat) (vars : List ID) (Γ : List Atom)

theorem classify_answer {a : Answer α} {c : CAnswer α} (h : classify solver fuel vars Γ a = some c) :
    c.answer = a := by
  simp only [classify] at h
  split at h
  · cases h
  · split at h <;> (simp only [Option.some.injEq] at h; subst h; rfl)

theorem mem_bridge {r : SearchResult α} {c : CAnswer α} (hc : c ∈ (bridge solver fuel vars Γ r).answers) :
    c.answer ∈ r.answers := by
  obtain ⟨a, ha, hac⟩ := List.mem_filterMap.mp hc
  rw [classify_answer solver fuel vars Γ hac]; exact ha

/-- **The bridge drops nothing that has a constrained instance**, for every solver and fuel. -/
theorem bridge_keeps {r : SearchResult α} {a : Answer α} (ha : a ∈ r.answers) {σ : Valuation}
    (hσ : Coherent σ) (hD : σ ⊨ a.map) (hN : NatAt σ vars) (hΓ : Models (envAt σ vars) Γ) :
    ∃ c ∈ (bridge solver fuel vars Γ r).answers, c.answer = a := by
  have hmod := envAt_models_store hσ hD hN hΓ
  cases hc : classify solver fuel vars Γ a with
  | none =>
    simp only [classify] at hc
    split at hc
    · rename_i hall
      exact absurd hmod (solve_all_closed solver hall _)
    · split at hc <;> cases hc
  | some c =>
    exact ⟨c, List.mem_filterMap.mpr ⟨a, ha, hc⟩, classify_answer solver fuel vars Γ hc⟩

/-- **T9, soundness and exactness of coverage.** The bridge's coverage with atoms is the search's,
for every solver and every solver fuel. -/
theorem coversC_bridge_iff {β : Type} [Semantics α β] (r : SearchResult α) (v : β) :
    CoversC vars Γ (bridge solver fuel vars Γ r).plain v ↔ CoversC vars Γ r.answers v := by
  constructor
  · rintro ⟨a, ha, σ, h⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    exact ⟨c.answer, mem_bridge solver fuel vars Γ hc, σ, h⟩
  · rintro ⟨a, ha, σ, hσ, hD, hI, hN, hΓ⟩
    obtain ⟨c, hc, rfl⟩ := bridge_keeps solver fuel vars Γ ha hσ hD hN hΓ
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

/-- **A confirmed answer's model is checked**: it models the answer's store (K12: lifting it to a
coherent valuation is not claimed here). -/
theorem confirmed_models {r : SearchResult α} {c : CAnswer α} {m : List Int}
    (hc : c ∈ (bridge solver fuel vars Γ r).answers) (hl : c.label = .confirmed m) :
    Models (envOf m) (storeOf vars Γ c.answer.map) := by
  obtain ⟨a, _, hac⟩ := List.mem_filterMap.mp hc
  simp only [classify] at hac
  split at hac
  · cases hac
  · split at hac
    · rename_i m' hm
      simp only [Option.some.injEq] at hac
      subst hac
      simp only [Label.confirmed.injEq] at hl
      subst hl
      obtain ⟨Δ, hΔ⟩ := findSome_modelOf _ hm
      exact solve_model_sound solver fuel _ _ Δ hΔ
    · simp only [Option.some.injEq] at hac; subst hac; cases hl

/-- **K11.** An exhaustive bridge result has an exhaustive search under it and no unresolved
answer. -/
theorem bridge_exhaustive {r : SearchResult α}
    (h : (bridge solver fuel vars Γ r).flags.exhaustive = true) :
    r.flags.exhaustive = true ∧ ∀ c ∈ (bridge solver fuel vars Γ r).answers, c.label.isUnresolved = false := by
  simp only [bridge, Flags.exhaustive, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    List.any_eq_false] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  refine ⟨by simp [Flags.exhaustive, h1, h2, h3], fun c hc => ?_⟩
  have := h4 c hc
  simpa using this

/-- **T12, generically.** At solver fuel 0 every answer is kept, unresolved. -/
theorem bridge_fuel0 (r : SearchResult α) :
    (bridge solver 0 vars Γ r).answers = r.answers.map fun a => ⟨a, .unresolved⟩ := by
  simp only [bridge]
  induction r.answers with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filterMap_cons, List.map_cons]
    rw [← ih]
    rfl

end Laws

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
      CoversC vars Γ (bridge solver fuel vars Γ (P.search k budget)).plain v := by
  obtain ⟨n, _, hn⟩ := Refining.search_complete P hG k budget hex
  refine ⟨n, fun m hm σ v hσ hv hN hΓ => ?_⟩
  obtain ⟨a, ha, hD, hI⟩ := hn m hm σ v hσ hv
  exact (coversC_bridge_iff solver fuel vars Γ _ v).mpr ⟨a, ha, σ, hσ, hD, hI, hN, hΓ⟩

end Complete

/-! ## Axioms (pinned) -/

/-- info: 'KicsLean.Linear.coversC_bridge_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms coversC_bridge_iff
/-- info: 'KicsLean.Linear.confirmed_models' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms confirmed_models
/-- info: 'KicsLean.Linear.Refining.bridge_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Refining.bridge_complete
/-- info: 'KicsLean.Linear.bridge_exhaustive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bridge_exhaustive
/-- info: 'KicsLean.Linear.bridge_fuel0' does not depend on any axioms -/
#guard_msgs in #print axioms bridge_fuel0
/-- info: 'KicsLean.Linear.bridge' does not depend on any axioms -/
#guard_msgs in #print axioms bridge

end KicsLean.Linear
