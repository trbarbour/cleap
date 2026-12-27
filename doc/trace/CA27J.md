# Step CA27J: how early two searches can differ (27 December)

Source: the brief CA27J in `doc/TASK-AGDA-CA27.md` (PR 1016). Base `d4b040b4e08da41f331411834f5893cb8300a5ec`. Report `doc/reports/REPORT-CA27J.md`. New files only: `agda/clients/CA27J/`, `agda/test/refused/CA27J/`, `agda/ca27j/`, `agda/caf3/inventory/CA27J.tsv`, the report and this page. It imports landed modules only, and nothing of CA26J, whose finding that answers use up subtrees it proves again in another form.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. Probes begin at CA11J's `by-rounds` | `Fresh.fresh`, and `by-rounds-in` in all statements | The types |
| R2. How soon an isolated difference can occur | `Earliest.Alone` | `not-before-2`, `alone`; `Controls.earliest` |
| R3. An indexed family in the tree syntax | `Fresh.tree-for`, `Earliest.Pair` | `fresh-shows`; `Controls.as-made` |
| R4. Its initial silent cost | One transition, the first letter of each word | `fresh-shows` |
| R5. Which limits and quotas expose it | `Words.Exposes-at` | `shown-by`, `hidden-from`; `check.py` |
| R6. Terminal against nonterminal | r empty or not in `Exposes-at` | `Controls.at-the-end`, `not-the-end`; `StatusInside` refused |
| R7. Replies with and without costs | The first argument of `Exposes-at` | `cost-shown-by`, `cost-hidden-from` |
| R8. A bound from below in the original horizon | `Needed.shifted` | `pages-needed-fresh`, `answers-needed-fresh`, with the notes that differ |
| R9. A matching bound from above | `Pages.by-fresh` | `fresh-find`, `fresh-few`; `SkipsTwo` refused |
| R10. What a beginning rules out | `Words.Whole` | `Held.whole`, `Earliest.every-whole`; `TwoLetters` refused; `check.py` |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA27J/*` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `test/refused/CA27J/*` | Refused, outside both | The core's | None |
| `ca27j/check.py` | A test, run by hand | | |

## Decisions, and what was rejected

**All words first, and then the family (R3, R10).** One comb with silent transitions before the exchange would have met the brief. But then the setup would have cost as much as the word, and the bound only about half of q. With the exact set of words the hard search needs one transition of setup, and the two bounds meet.

**A plan before the tree (R3).** `Fresh.Plan` says for each letter how many subtrees are held after it, so that none is left at the end. The tree follows from it. The other way, all gaps as choices and failures at the end, makes the search longer than the word.

**CA25K's bound taken over, and not proved again (R8).** A caller of the search becomes a caller of the snapshot. That costs one lemma for both kinds of reply.

**The page for 2 in place of those for 0, 1 and 2 (R9).** The model showed that it is enough. CA25K's caller stays as it is: for a place inside a search the page for 0 is needed.

**The least budget and not only a budget (R9).** `by-fresh` reads from the status whether the first difference is at 1 or at 2, so its result is the same as CA25K's `apart`.

## Left open

See the report, section 6.
