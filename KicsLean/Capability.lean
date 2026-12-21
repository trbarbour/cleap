import KicsLean.SearchSound
import KicsLean.SplitComplete
theorem CleapLibraryModule.KicsLean.Capability.runtime : True := trivial

/-!
# KicsLean.Capability: the fixed capability statements (step E1, E1.0, decision K1)

doc/TASK-E1.md; doc/DESIGN.md L22, D32. A capability is a fixed proposition about a program,
stated once here. The generator, or a user, registers a **proof** of it for a query; nobody
registers a statement (`#logic_capabilities` in `Cleap.Meta.Capability` checks each registered
proof against the statement below with `isDefEq`).

* `Iterates P`: running with more fuel refines (`Refining.refines`). With it, `P` is a
  `Refining` program and `Refining.search` accepts it (C5).
* `GoodAtEveryFuel P`: the top of every run is good (G9, G10), the hypothesis of the
  soundness and completeness theorems of the search (S2, S3, E2); since step B7 at the split
  interface's goodness, with a stated bridge to the untyped one per flat type.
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

/-- **Capability `good`.** Every run is good at its top, at the empty scope of the split interface
(`Simulates.Good []`, step P5), the goodness of the claim theorems (step B7, Y4). -/
def GoodAtEveryFuel [NonDet α] [Normalize α] [Semantics α β] [Simulates α β]
    (P : Program α) : Prop :=
  ∀ n, Simulates.Good [] (P n Supply.root)

/-! ## The bridge to the untyped goodness (step B7, Y4, H5)

The search theorems of step 2c (`Refining.search_exact`) assume the untyped goodness
`Completes.Good`. For each flat type the two goodness predicates are related by a **stated lemma**,
proved once; no theorem relies on two independently synthesised instances unfolding to the same
predicate. The reference numbers and bits are here; every generated flat type gets `T.L.good_untyped`
from the connection (`Cleap.Meta.Connect`), through its reference's. -/

/-- The lifted numbers: the split goodness at the empty scope is the untyped goodness. -/
theorem _root_.KicsLean.N.L.good_untyped (t : N.L) : Simulates.Good [] t ↔ Completes.Good t :=
  Iff.rfl

/-- The lifted bits. -/
theorem _root_.KicsLean.Bool.L.good_untyped (t : Bool.L) : Simulates.Good [] t ↔ Completes.Good t :=
  Iff.rfl

/-- Goodness at every fuel, untyped, through a bridge. -/
theorem GoodAtEveryFuel.untyped [NonDet α] [Normalize α] [Semantics α β] [Agrees α β]
    [Completes α β] [Simulates α β] {P : Program α}
    (hB : ∀ t : α, Simulates.Good [] t → Completes.Good t) (hG : GoodAtEveryFuel P) :
    ∀ n, Completes.Good (P n Supply.root) :=
  fun n => hB _ (hG n)

/-- **Exactness, derived.** An iterating program that is good at every fuel gets the conclusion
of `Refining.search_exact` for every exhaustive search, through the bridge `hB` of its type. -/
theorem exact_of [NonDet α] [Normalize α] [Semantics α β] [Agrees α β] [Completes α β]
    [Simulates α β] [ApproxOrder α] [LawfulProbe α] {P : Program α} (hI : Iterates P)
    (hG : GoodAtEveryFuel P) (hB : ∀ t : α, Simulates.Good [] t → Completes.Good t) (k budget : Nat)
    (hex : (hI.refining.search k budget).flags.exhaustive = true) :
    ∃ n₀, ∀ (v : β),
      ((∃ a ∈ (hI.refining.search k budget).answers, ∃ σ, Coherent σ ∧ (σ ⊨ a.map) ∧
          Instance σ a.value v) →
        answersRaw P v) ∧
      ((∃ m σ, n₀ ≤ m ∧ Coherent σ ∧ Semantics.sem σ (P m Supply.root) = .value v) →
        ∃ a ∈ (hI.refining.search k budget).answers, ∃ σ, Coherent σ ∧ (σ ⊨ a.map) ∧
          Instance σ a.value v) :=
  Refining.search_exact hI.refining (hG.untyped hB) k budget hex

end KicsLean.Capability
