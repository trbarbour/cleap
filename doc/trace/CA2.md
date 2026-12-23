# Step CA2: an independent meaning for the Agda study (23 December)

Source: `doc/TASK-CA2.md`, from `doc/REVIEW-CA0-CA1.md`, approved by Tim on 23 December. Report `doc/reports/REPORT-CA2.md`. All code is under `agda/`. Nothing in the Lean build changed.

| Part | Requirement | Verified by |
| --- | --- | --- |
| `Meaning.Demand`: `Exp`, `Part`, the judgement `_⊢_⇓_` | W1, W2; L5, L6, L15 | Agda; `check.sh` refuses an import of the runtime into `Meaning`, tried with one put in by hand |
| `Meaning.Answers`: `⟦_⟧`, `derivations`, `results`, `results≅` | W2; L13 | Agda: a one-to-one correspondence |
| `Meaning.Contract` | W3 | `refl`; `failed-sum-absent` |
| `Agreement` | W3, both sides | `refl`, on nine programs |
| `Kics.Supplies`: `siblings`, `own-left`, `own-right`, `Apart`, `apart` | W4; L24 | Agda; `apart-ok`, `collision`, `apart-holds`, `apart-fails` in `Kics.Counting` |
| `Kics.Runtime`: `height`, `exhausts`, `runAll` | W5; L19 | Agda |
| `Kics.Runtime`: `exact`, `find-sound`; `Verdict` with a correspondence | W6; L17, L18 | Agda; `merged-refused`, `two-ways-counted` |
| `Kics.Bag`: positions in lists as one-to-one correspondences | W2, W6 | Agda |
| Three more generated programs, compiled | W3 | `expected/answers.txt` |

## Decisions, and what was rejected

**Demand as a part of a value.** The usual account of call-by-need threads a heap of suspended computations. It would have been easy to run, but its derivations mention the order of evaluation and the state of the heap, and CA4 would have to relate both to a tree. Here a binding has one value and a use demands a part of it, so sharing is in the shape of the rule.

**The binding's value is given to the judgement, and not only collected from it.** In a first version the rules only collected demands and joined them. Then one use of `x` could demand 0 and another 1, since nothing said that they read the same value. That is the very fault this step is to detect. Now both read `ρ`.

**Demand is exact.** If it could be less than what was evaluated, an unused choice would be counted.

**The judgement is defined by recursion on the expression**, one rule for each form, and not as an inductive family. Matching on such a family relies on injectivity of constructors, which doesn't compute under transport in Cubical Agda.

**Correspondences throughout, and not pairs of maps**, for the reason in section 3 of the review.

**No claim that identities are globally unique.** It is false, and nothing needs it.

## Left open

The theorem that translation preserves the meaning, and with it the premise `Apart` (CA4). Source terms taken from declarations (CA3). Unknowns and narrowing.
