# Step CA11C: compressed decision paths (24 December)

Source: `doc/TASK-AGDA-AFTER-474.md`, CA11C and the common brief (PRs 478 and 481). Report `doc/reports/REPORT-CA11C.md`. Code in `agda/clients/CA11C/`, `agda/test/refused/CA11C/` and `agda/ca11c/`. The runtime, CA10D's trie, shared modules, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A persistent compressed trie; labels, terminal bindings, splits at an exact prefix or first disagreement | `Compressed.Trie`, `Meet`, `putM` | `Agreement.at-put`; `Size.put-compact`, `put-nodes` |
| A cheap empty state | `leaf` | A key put into it isn't copied: `counts` |
| CA9B's three laws, agreement with list lookup under updates | `Store.tries-lawful`, `Agreement.extend` | The core's mode |
| Ordered search equality including cuts, each successor by itself | `same-outcome`, `same-waiting`, `left-successor`, `right-successor` | The core's mode; `test/refused/CA11C/CrossedSuccessor` |
| Empty keys, internal terminals, both orders, shadowing, last bits, repeated decisions, sibling leakage | `Controls` | By `refl`; `InsideLabel`, `ReplacedLabel`, `ForgottenPrefix`, `LeakingSibling`; `run.py fault` |
| The unmodified list and CA10D's trie, same join, layout and demand; Late, `upTo`, triangle | `agda/ca11c/Main.agda`, `run.py measure` | Outputs compared with CA10F's inequalities first |
| Comparisons, splitting and copied nodes counted separately | `Count` | An account from the set of keys (`run.py check`); GHC's profile |
| Retention of long backing words | `Size.built-bits`; `Workloads.own`, `far` | `run.py memory` |
| Number of choices apart from common-prefix length | `Deep.calls`, `Deep.pairs`; `Workloads.far` | `run.py measure` |
| Report the crossover; leave automatic selection open | Report, sections 1 and 6 | |

## Decisions, and what was rejected

**A label is a list of its own bits**, and not a word with a length. The slice would split without copying, but it would keep the whole word alive, and each comparison would also count down a number. The list's remainders share the old cells already, so only a disagreement copies.

**Edge and node are one constructor.** Two would allow an edge to end in an edge, and the invariant would have to exclude it.

**`meet` copies nothing, and `common` walks again** when a split needs the prefix. One walk that builds the prefix as it goes would allocate on every lookup and update.

**The two searches are written out**, as in CA10D, and not made generic in the store: compiled code would then get the store as a run-time argument, and the comparison with CA10D's code would not be fair.

**The size bounds are theorems, the costs are counts.** The bounds hold for any keys. The counts need the search's laziness, which is observed.

## Left open

Which store the study uses, and any choice at run time (Tim, after the joint review). A combined lookup and update.
