import KicsLean.Search
theorem CleapLibraryModule.KicsLean.Fair.runtime : True := trivial

/-!
# KicsLean.Fair: resources, stages and a fair schedule (step F1, F1.0)

doc/TASK-F1.md (K2, K4, K8, K12); doc/DESIGN.md L19, D23, Q18.

A search spends two resources: **fuel** (narrowing depth of the lifted program) and **nodes**
(probes per round). The iterative search `Refining.search` grows the fuel as 1, 2, 4, … and
keeps the node budget constant, which D23 calls a stopgap: a finite answer behind a growing
competing branch is never reached (`Cleap.Tests.Fairness.behind2`).

* `Stage`: one round's resources. The resource order is componentwise (`Stage.le`).
* `searchStages stop P stages acc`: the accumulated search over any list of stages, with
  D23's reporting (each decision path once) and its stop rule (K8: a stage stops the search
  only when its flags say exhaustive).
* `fairStages base k`: the coupled schedule of Q18, stage `j ≤ k` with fuel `2 ^ j` and
  nodes `base * 2 ^ j`; `Refining.searchFair`.
* `searchRounds_eq_searchStages`: the old search is the constant-budget instance (T0).

`Refining.search` is unchanged (K4). A solver allowance (K12) would be a third field of
`Stage`; no theory produces `undecided` yet.
-/

namespace KicsLean

/-- The resources of one round: fuel for the program, nodes for the search. -/
structure Stage where
  fuel : Nat
  nodes : Nat
  deriving DecidableEq, Repr

namespace Stage

/-- The resource order: componentwise. -/
def le (s t : Stage) : Prop := s.fuel ≤ t.fuel ∧ s.nodes ≤ t.nodes

instance : LE Stage := ⟨le⟩

instance (s t : Stage) : Decidable (s ≤ t) :=
  inferInstanceAs (Decidable (s.fuel ≤ t.fuel ∧ s.nodes ≤ t.nodes))

theorem le_refl (s : Stage) : s ≤ s := ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem le_trans {s t u : Stage} (h₁ : s ≤ t) (h₂ : t ≤ u) : s ≤ u :=
  ⟨Nat.le_trans h₁.1 h₂.1, Nat.le_trans h₁.2 h₂.2⟩

end Stage

variable {α : Type} [Normalize α]

/-- One round at the stage's resources. -/
def searchStage (P : Program α) (st : Stage) : Result α := searchAt P st.fuel st.nodes

/-- Run the given stages, reporting an answer only if no earlier one had the same decision
path (D23). With `stop`, stop after the first exhaustive stage (K8). `perRound` records the
fuel, the nodes visited and the new answers of each stage run. -/
def searchStages (stop : Bool) (P : Program α) : List Stage → SearchResult α → SearchResult α
  | [], acc => acc
  | st :: sts, acc =>
    let r := searchStage P st
    let new := r.answers.filter (fun a => !(acc.answers.any (fun b => a.map.sameAs b.map)))
    let acc' : SearchResult α :=
      ⟨acc.answers ++ new, r.flags, acc.perRound ++ [(st.fuel, r.nodes, new.length)]⟩
    if stop && r.flags.exhaustive then acc' else searchStages stop P sts acc'

/-- **T0.** The old accumulated search is the instance with a constant node budget. -/
theorem searchRounds_eq_searchStages (stop : Bool) (P : Program α) (budget : Nat) :
    ∀ (ns : List Nat) (acc : SearchResult α),
      searchRounds stop P budget ns acc =
        searchStages stop P (ns.map fun n => ⟨n, budget⟩) acc
  | [], _ => rfl
  | n :: ns, acc => by
    simp only [searchRounds, searchStages, searchStage, List.map_cons]
    by_cases h : (stop && (searchAt P n budget).flags.exhaustive) = true
    · exact (ite_eq_left h).trans (ite_eq_left h).symm
    · exact (ite_eq_right h).trans ((searchRounds_eq_searchStages stop P budget ns _).trans (ite_eq_right h).symm)

/-- The coupled schedule (Q18, K2): stage `j ≤ k` has fuel `2 ^ j` and nodes `base * 2 ^ j`. -/
def fairStages (base k : Nat) : List Stage :=
  (List.range (k + 1)).map fun j => ⟨2 ^ j, base * 2 ^ j⟩

/-- The flags of a run in which no stage ran (W10 of doc/TASK-C1b.md, D23): `budgetCut`, since
no resource was given, so a run of no stages never reports exhaustive. Any stage run replaces
them with its own flags. -/
def Flags.noRun : Flags := ⟨false, true, false⟩

/-- The accumulator a run over stages starts from. -/
def startAcc {α : Type} : SearchResult α := ⟨[], Flags.noRun, []⟩

/-- The flags of the start accumulator don't matter once a stage runs. -/
theorem searchStages_cons_acc (stop : Bool) (P : Program α) (st : Stage) (sts : List Stage)
    (as : List (Answer α)) (f g : Flags) (pr : List (Nat × Nat × Nat)) :
    searchStages stop P (st :: sts) ⟨as, f, pr⟩ = searchStages stop P (st :: sts) ⟨as, g, pr⟩ := rfl

/-- Default nodes of the first fair stage. -/
def fairBase : Nat := 16

/-- **The fair iterative search** (F1): the stages of `fairStages base k`, stopping after the
first exhaustive one. Like `Refining.search`, it takes a program with its refinement proof,
which justifies reporting each decision path once and the early stop. -/
def Refining.searchFair [ApproxOrder α] (P : Refining α) (k : Nat) (base : Nat := fairBase) :
    SearchResult α :=
  searchStages true P.run (fairStages base k) startAcc

theorem fairStages_mono (base : Nat) {i j : Nat} (h : i ≤ j) :
    (⟨2 ^ i, base * 2 ^ i⟩ : Stage) ≤ ⟨2 ^ j, base * 2 ^ j⟩ :=
  ⟨Nat.pow_le_pow_right (by decide) h, Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)⟩

end KicsLean
