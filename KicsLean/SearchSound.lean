import KicsLean.Accumulated
theorem CleapLibraryModule.KicsLean.SearchSound.runtime : True := trivial

/-!
# KicsLean.SearchSound: soundness of the list `Refining.search` reports (step 3i, I0)

Steps 2c and 2d proved soundness per round (`searchAt_wellScoped` (W3),
`searchAt_answers_good` (S2), `searchAt_has_instance` (S3)) and completeness for the list
the iterative search reports (`Refining.search_complete`, E2). The end-to-end theorem of
step 3i (doc/TASK-3i.md, T3 and T4) needs soundness for that list too. Every reported
answer was reported by one of the rounds the search ran (`searchRounds_mem`), so the
per-round theorems carry over:

* `Refining.search_wellScoped` (W3): every reported map is well-scoped;
* `Refining.search_answers` (S2): every instance of a reported answer is an answer;
* `Refining.search_has_instance` (S3): every reported answer has one.

Each assumes that the program is good at every fuel, as E2 does.
-/

namespace KicsLean

section Sound

variable {α β : Type} [Normalize α]

/-- Every answer that the rounds report was already accumulated, or was reported by one of
the rounds run. -/
theorem searchRounds_mem (stop : Bool) (P : Program α) (budget : Nat) :
    ∀ (ns : List Nat) (acc : SearchResult α), ∀ a ∈ (searchRounds stop P budget ns acc).answers,
      a ∈ acc.answers ∨ ∃ n ∈ ns, a ∈ (searchAt P n budget).answers
  | [], acc, a, ha => Or.inl ha
  | n :: ns, acc, a, ha => by
    simp only [searchRounds] at ha
    -- The accumulator after round `n`.
    have hacc : ∀ b ∈ (acc.answers ++ (searchAt P n budget).answers.filter
        (fun a => !(acc.answers.any (fun b => a.map.sameAs b.map)))),
        b ∈ acc.answers ∨ ∃ m ∈ n :: ns, b ∈ (searchAt P m budget).answers := by
      intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact Or.inl hb
      · exact Or.inr ⟨n, List.mem_cons_self, (List.mem_filter.mp hb).1⟩
    split at ha
    · exact hacc a ha
    · rcases searchRounds_mem stop P budget ns _ a ha with h | ⟨m, hm, h⟩
      · exact hacc a h
      · exact Or.inr ⟨m, List.mem_cons_of_mem _ hm, h⟩

/-- Every answer `Refining.search` reports was reported by some round. -/
theorem Refining.search_mem [ApproxOrder α] (P : Refining α) (k budget : Nat) :
    ∀ a ∈ (P.search k budget).answers, ∃ n, a ∈ (searchAt P.run n budget).answers := by
  intro a ha
  rcases searchRounds_mem true P.run budget (rounds k) ⟨[], Flags.none, []⟩ a ha with h | ⟨n, _, h⟩
  · cases h
  · exact ⟨n, h⟩

variable [Semantics α β] [Agrees α β] [Completes α β] [ApproxOrder α]

/-- **W3 for the reported list.** Every map that `Refining.search` reports for a program
good at every fuel is well-scoped. -/
theorem Refining.search_wellScoped (P : Refining α)
    (hG : ∀ n, Completes.Good (P.run n Supply.root)) (k budget : Nat) :
    ∀ a ∈ (P.search k budget).answers, a.map.WellScoped := by
  intro a ha
  obtain ⟨n, hn⟩ := Refining.search_mem P k budget a ha
  exact searchAt_wellScoped P.run n budget (hG n) a hn

/-- **S2 for the reported list.** Every instance of a reported answer is an answer of the
program. -/
theorem Refining.search_answers (P : Refining α)
    (hG : ∀ n, Completes.Good (P.run n Supply.root)) (k budget : Nat) :
    ∀ a ∈ (P.search k budget).answers, ∀ (σ : Valuation) (v : β), Coherent σ →
      (σ ⊨ a.map) → Instance σ a.value v → answersRaw P.run v := by
  intro a ha
  obtain ⟨n, hn⟩ := Refining.search_mem P k budget a ha
  exact searchAt_answers_good P.run n budget (hG n) a hn

/-- **S3 for the reported list.** Every reported answer has an instance, which is an answer
of the program. -/
theorem Refining.search_has_instance (P : Refining α)
    (hG : ∀ n, Completes.Good (P.run n Supply.root)) (k budget : Nat) :
    ∀ a ∈ (P.search k budget).answers, ∃ (σ : Valuation) (v : β), Coherent σ ∧
      (σ ⊨ a.map) ∧ Instance σ a.value v ∧ answersRaw P.run v := by
  intro a ha
  obtain ⟨n, hn⟩ := Refining.search_mem P k budget a ha
  exact searchAt_has_instance P.run n budget (hG n) a hn

/-- **Exactness of an exhaustive search.** For a good refining program whose search reports
exhaustive, the values covered by the reported answers are exactly the program's answers
from the last round's fuel on: soundness (S2) one way, E2 the other. The fuel condition is
existential, as in E2; a program whose answer set doesn't depend on fuel beyond that point
(for example one proved to have a fixed denotation) gets an unconditional equality. -/
theorem Refining.search_exact [LawfulProbe α] (P : Refining α)
    (hG : ∀ n, Completes.Good (P.run n Supply.root)) (k budget : Nat)
    (hex : (P.search k budget).flags.exhaustive = true) :
    ∃ n₀, ∀ (v : β),
      ((∃ a ∈ (P.search k budget).answers, ∃ σ, Coherent σ ∧ (σ ⊨ a.map) ∧
          Instance σ a.value v) →
        answersRaw P.run v) ∧
      ((∃ m σ, n₀ ≤ m ∧ Coherent σ ∧ Semantics.sem σ (P.run m Supply.root) = .value v) →
        ∃ a ∈ (P.search k budget).answers, ∃ σ, Coherent σ ∧ (σ ⊨ a.map) ∧
          Instance σ a.value v) := by
  obtain ⟨n₀, _, hcov⟩ := Refining.search_complete P hG k budget hex
  refine ⟨n₀, fun v => ⟨?_, ?_⟩⟩
  · rintro ⟨a, ha, σ, hc, hs, hi⟩
    exact Refining.search_answers P hG k budget a ha σ v hc hs hi
  · rintro ⟨m, σ, hm, hc, hv⟩
    obtain ⟨a, ha, hs, hi⟩ := hcov m hm σ v hc hv
    exact ⟨a, ha, σ, hc, hs, hi⟩

end Sound

end KicsLean
