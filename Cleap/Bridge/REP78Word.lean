import Cleap.Bridge.REP61Tight
import Cleap.Bridge.REP62Tight

/-!
# Cleap.Bridge.REP78Word: the tight tables of steps REP61 and REP62 are the same (step REP78)

doc/TASK-LEAN-AFTER-867.md; doc/DESIGN.md D24, D33, Q22. Step REP61 has tight tables as lists of tails, with the empty tail,
and gives each a normal form. Step REP62 has them as sets of words, and shows that some normal ones don't exist.

* **`tight_words`**: a list is a tight table of step REP61 exactly if its members are one of step REP62, the empty tail is
  there, and no tail is there twice. The empty tail is a premise of its own: `REP78Seven.no_empty` is a table without it.
* `runs_normal`: the normal forms are the same.
* **`none_of_normal`**: so if there is no normal set of words for some fields, there is no tight list at all.
* **`above_low`**: then a list that meets the condition of step REP46 has more tails than the bound.
-/

namespace Cleap.Trace.Obs.FieldsEnv

variable {α : Type} [DecidableEq α] {ws : List (List α)} {xs : List α}

/-- **The two definitions agree**, under the premise that the empty tail is there. -/
theorem tight_words : Tight ws xs ↔ Search.Tight xs (· ∈ ws) ∧ [] ∈ ws ∧ ws.Nodup :=
  ⟨fun h => ⟨⟨fun w hw => ⟨h.nodup w hw, h.over w hw⟩, h.each, fun m hm w v hw hv => h.once m hm w hw v hv⟩,
      h.empty, h.distinct⟩,
    fun ⟨h, h₀, hn⟩ => ⟨h₀, hn, fun w hw => (h.word w hw).1, fun w hw => (h.word w hw).2, h.some,
      fun m hm w hw v hv => h.one m hm w v hw hv⟩⟩

omit [DecidableEq α] in
theorem runs_normal : Runs ws xs ↔ Search.Normal xs (· ∈ ws) := Iff.rfl

/-- **No normal set of words, no tight list**: step REP61 brings each list into normal form. -/
theorem none_of_normal (hx : xs.Nodup) (no : ∀ F : List α → Prop, Search.Tight xs F → ¬ Search.Normal xs F) :
    ¬ Tight ws xs := fun h =>
  have n := normalize hx h
  no _ (tight_words.mp n.1).1 n.2.1

/-- **Then one tail more is needed.** The empty tail is part of the condition. -/
theorem above_low (hx : xs.Nodup) (h₂ : 2 ≤ xs.length)
    (no : ∀ F : List α → Prop, Search.Tight xs F → ¬ Search.Normal xs F) (h : Passes ws (wanted xs) xs) :
    low xs.length < ws.length :=
  Nat.lt_of_not_le fun hl => none_of_normal hx no ((tight_iff hx h₂).mpr ⟨h, hl⟩)

end Cleap.Trace.Obs.FieldsEnv
