# Step CA12G: a source meaning for a match on a pair (24 December)

Source: [CA12G](../TASK-AGDA-AFTER-488.md#ca12g) (PR 502), and [the review, section 2](../REVIEW-AGDA-THROUGH-488.md). Report [`doc/reports/REPORT-CA12G.md`](../reports/REPORT-CA12G.md). Starting commit `358a91a185df26274b9823186eb7c33230a65e7b`. New files only: `agda/clients/CA12G/`, `agda/test/refused/CA12G/`, the report and this page.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| One nonrecursive match on a pair of naturals, in a local extension | `Source.Matchᴾ`, `_⊢_⇓ᴾ_` | Agda; the bag `⟦_⟧ᴾ` by `derivationsᴾ` |
| Arms that ignore both fields, select either one, or read both | `Programs.neither`, `onlyFirst`, `onlySecond`, `swapped`, `choose` | `Cases` sections 1 to 3, lists written by hand |
| The constructor's demand, even for a constant arm | `Source.constructor-demanded`, `strict` | `neither-no`, `demand-neither`; refused `LeftOut`, `NoneDemanded` |
| Explicit binder order | `Source.opened`; `Unfoldsᴾ.at-pair` | Refused `BinderOrder` |
| Demand combination | The rule's join; `match-below`, `match-demand-once` | `demand-first`, `demand-second`, `two-uses` |
| Branch sharing | `Unfoldsᴾ.at-choice`; `Trᴾ.apart` | `choose-two`: the arm's one label under both pairs |
| Operational correspondence to the lifted example | `Pair.link`, with CA11G's `forceᴾ`; `choose-unfolds` for CA11G's `chooseᴸ` | Agda, premises by `refl` |
| Correspondence with the source | `Correspond.answers≅`; `Pair.Demanded`, `Observed`, `closedᴾ` | Agda; `three-ways`, `two-ways` |
| Which observer sees the result | `Asks`, for `link`; `Demanded` and `Observed` for the theorem | `asks-nothing` |
| Absent demand, failure before the pair, failing fields | `built`, `built-is-force`; `told-apart` | `absent-lifted`, `absent-pair`, `absent-match`, `before-pair`, `in-fields`, `not-told-apart` |
| A choice of pairs, independent fields, one field read twice | `twoPairs`, `twoFields`, `firstTwice` | `neither-two`, `swapped-source`, `swapped-program`, `twice-fields`; refused `SplitField` |
| Refute eager full observation | `not-eager`, `eager-count` | Agda; refused `EagerPair` |
| Refute the unconditional constant | `not-constant`, `not-constant-if-built`; what holds is `constant-law` | Agda; refused `ConstantArm` |
| Labels preserved, or the statement that loses them named | `pair-labels`, `same-end`, `closed-labels` | `two-labels`; report, section 5 |
| `MatchOnPair` stays green | Untouched | `agda/scripts/check.sh` |
| A semantic proposal before syntax | Report, sections 2 and 9 | Review |

## Audit record

| Path | Class | Reachable builtins and reason |
| --- | --- | --- |
| `clients/CA12G/{Source,Correspond,Pair,Programs,Cases}.agda` | Checked core, `--safe --cubical-compatible`, warnings fatal | Basic data (`Bool`, `Nat`, `List`, `Maybe`, `Sigma`, `Unit`, `Equality`), and through the generator and `derive` also `Reflection` with `Char`, `String`, `Float`, `Int`, `Word`. What reflection makes is checked again by Agda. No `Strict` |
| `test/refused/CA12G/*.agda` (six) | Refusals | Must not check |

No exclusions, no executable support and no inventory entry, since no gate is live on the base.

## Decisions, and what was rejected

**The match as a pair of existing terms, not a second `Exp`.** The brief asks for one match. A second language would repeat ten modules.

**The demand of a constant arm is `pairᵖ ⊥ᵖ ⊥ᵖ`.** The domain of partial values could already say this. No new demand was needed.

**The main theorem over six facts.** `Tr` is closed, and the helpers of `Link.Correct` are private. The alternative was to copy its proof for the match alone, which would leave open whether the two theorems agree. `of-translation` answers that.

**Decisions joined by CA9C's `merge-least`** in place of the private lemmas on lists in `Link.Correct`. The labels of the match are then a least union by construction (`ended-least`).

**CA11G's `forceᴾ` and `chooseᴸ` are imported, not restated.** They have landed. Nothing from a pending branch is used.

## Left open

Nesting, and a match under a binder. The clause for `Meaning.Narrow`. A term proposed by `certify`. Order of answers.
