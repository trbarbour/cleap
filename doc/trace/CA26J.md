# Step CA26J: hard probes from real searches (26 December)

Source: the brief CA26J in `doc/TASK-AGDA-CA26.md` (PR 975). Base `aa683e364f5bcb4fb99c9f21cb377e7c0590e88b`. Report `doc/reports/REPORT-CA26J.md`. New files only: `agda/clients/CA26J/`, `agda/test/refused/CA26J/`, `agda/ca26j/`, `agda/caf3/inventory/CA26J.tsv`, the report and this page. It imports landed modules only, and nothing of CA25K or CA26I.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. Pairs in which an answer moves across one silent transition | `Words.Exchange`, `Pairs.Places` | The proofs, for every p, v and r |
| R2. The larger pages agree | `Pairs.larger-pages` | The proof; `Controls.first-place`; `LargerPage` refused |
| R3. Which budgets and quotas tell them apart | `Words.Tells`; `Pairs.told-by`, `not-told`, `budget`, `stays` | The proofs, in both directions; `Controls.second-place` |
| R4. Reached by a search, for a growing family | `Reached.at-place-is`, `beginning-shows` | The proofs, for every pattern |
| R5. What the transition rules forbid | `Owed.allowed`, `after-so-many`, `no-answer-first` | The proofs; `AnswerFirst` refused |
| R6. Both stores | All statements are for two stores h and h′ | By CA24C's `notes-alike`; `Controls` has all four pairs |
| R7. The place of the difference, and the final status | `Tells`, second part | `Controls.last-place`, `not-the-last`; `StatusOnly` refused |
| R8. By CA24C, and no made-up session records | `no-difference`, `notes`; `at-place` is one request to `by-rounds-in` | No session is written down but in `Controls.a-search`, which computes one |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA26J/*` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `test/refused/CA26J/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**All patterns, and not one family (R4).** A family with a fixed regular beginning needs the same comb. With all patterns the hard pairs are one case, and later studies have a real search for any example.

**Leaves on a comb (R4).** To build a tree whose fresh search shows the pattern at once isn't always possible (R5). Putting the leaves aside first costs n + 1 silent transitions and needs no case for each letter.

**Statements about sessions that show a pattern, and not about these places (R3).** Then the places and the beginnings are two uses of one proof.

**A sum of two cases for the requests that tell (R3).** With w = i + 1 alone the other direction is false: at the last place a request for a + 1 answers shows another status.

**What waits counts twice (R5).** With the pending subtrees alone a new round would add as many as waited, and no bound for one transition would hold.

## Left open

See the report, section 6.
