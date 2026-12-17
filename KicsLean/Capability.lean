import KicsLean.SearchSound

/-!
# KicsLean.Capability: the fixed capability statements (step E1, E1.0, decision K1)

doc/TASK-E1.md; doc/DESIGN.md L22, D32. A capability is a fixed proposition about a program,
stated once here. The generator, or a user, registers a **proof** of it for a query; nobody
registers a statement (`#logic_capabilities` in `Cleap.Meta.Capability` checks each registered
proof against the statement below with `isDefEq`).

* `Iterates P`: running with more fuel refines (`Refining.refines`). With it, `P` is a
  `Refining` program and `Refining.search` accepts it (C5).
* `GoodAtEveryFuel P`: the top of every run is good (G9, G10), the hypothesis of the
  soundness and completeness theorems of the search (S2, S3, E2).
* **Exactness** is not a separate capability: `exact_of` derives it from the two above for any
  lifted type with a lawful probe, as the conclusion of `Refining.search_exact`.

Source-level correspondence needs the source semantics and is stated in the bridge
(`Cleap.Bridge.Capability`), since this runtime imports nothing from `Cleap`.
-/

namespace KicsLean.Capability

variable {α β : Type}

/-- **Capability `iterates`.** More fuel refines. -/
def Iterates [ApproxOrder α] (P : Program α) : Prop :=
  ∀ {n m : Nat} (s : Supply), n ≤ m → ApproxOrder.le (P n s) (P m s)

/-- The `Refining` program of an iterating program. -/
def Iterates.refining [ApproxOrder α] {P : Program α} (h : Iterates P) : Refining α :=
  ⟨P, h⟩

/-- **Capability `good`.** Every run is good at its top. -/
def GoodAtEveryFuel [Normalize α] [Semantics α β] [Agrees α β] [Completes α β]
    (P : Program α) : Prop :=
  ∀ n, Completes.Good (P n Supply.root)

/-- **Exactness, derived.** An iterating program that is good at every fuel gets the conclusion
of `Refining.search_exact` for every exhaustive search. -/
theorem exact_of [Normalize α] [Semantics α β] [Agrees α β] [Completes α β] [ApproxOrder α]
    [LawfulProbe α] {P : Program α} (hI : Iterates P) (hG : GoodAtEveryFuel P) (k budget : Nat)
    (hex : (hI.refining.search k budget).flags.exhaustive = true) :
    ∃ n₀, ∀ (v : β),
      ((∃ a ∈ (hI.refining.search k budget).answers, ∃ σ, Coherent σ ∧ (σ ⊨ a.map) ∧
          Instance σ a.value v) →
        answersRaw P v) ∧
      ((∃ m σ, n₀ ≤ m ∧ Coherent σ ∧ Semantics.sem σ (P m Supply.root) = .value v) →
        ∃ a ∈ (hI.refining.search k budget).answers, ∃ σ, Coherent σ ∧ (σ ⊨ a.map) ∧
          Instance σ a.value v) :=
  Refining.search_exact hI.refining hG k budget hex

end KicsLean.Capability
