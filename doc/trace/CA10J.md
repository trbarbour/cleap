# Step CA10J: the joint step of the Agda round (24 December)

Source: `doc/STREAMS.md`, "Agda after the joint review", paragraph "Handoff" (PR 453), and `doc/REVIEW-AGDA-THROUGH-451.md`, section 6. Report `doc/reports/REPORT-CA10J.md`. Code in `agda/clients/CA10J/`, `agda/test/refused/CA10J/` and `agda/ca10j/`. Shared modules, the packages' own files, `check.sh`, CI and the pin are unchanged.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| Join A and B on their common source | `Linked`, `RightFirst.right-first`, `right-follows` | Core; `refused/CA10J/WrongSide` |
| Check the completed bag | `completed-bag`, `completed-score` | Core |
| Check a label-sensitive client | `placed` and its laws; `Places`, with CA10A's `Consumer` | `Controls.front-to-back`, `not-in-place`; `places.txt`; `refused/CA10J/PlacedInCut` |
| Apply E only where its hypotheses hold | `Progress`: `right-ordered`, `right-persists`, `right-finishes` proved for the right-first search before any conclusion | Core |
| Run F with D against the original | `Agreement.one-outcome`, `closed-by`; `joint.py check`, `measure` | CA10F's vectors and inequalities, on four searches |
| Use C's controls | Generated identifiers, `Late`; layout rows; interleaving; profile in place of `unlooked` | `Controls.bound-on-chain`, `no-bound`; `refused/CA10J/WithoutLookups` |
| Branching faults are caught | `Controls.leaks-seen` | `refused/CA10J/LeakingOnWorkload` |
| Recheck the combined roots with CAF2 | `agda/ca10j/roots.txt` | `agda/caf2/run.sh roots`, by hand |
| Should the `join` wait (raised by B and C) | Columns "waiting"; `joint.py printed`, `trial` | `recorded/` |
| Consider G separately for reuse | Report, section 6 | |
| Bring decisions to Tim | Report, section 7 | |

## Decisions, and what was rejected

**One record for a linked program**, holding one translation. The alternative, a statement for CA8's queries and another for CA10F's family, proves everything twice. One translation for all fuels and searches is needed: CA10E shows that two make labels meaningless.

**The laws about more fuel are proved along the right-first tree.** They could be carried over `mirror` from the left-first search. The order of a sublist would then have to be reversed too, which is longer than the recursion, and the second search would rest on the first.

**Four searches as separate definitions**, and no search that is generic in store and `join`. The measured code is then the steps' own, with no dictionary.

**The runtime's `join` is tried on a copy.** Changing the shared runtime is for Tim to decide. The trial compiles the runtime's own search, so its figure isn't that of CA10C's copy.

**`Agda.Builtin.Strict` isn't added to CAF2's list.** The two programs that reach it hold no proof. Rewriting them would hide a question that CI has to settle.

## Left open

The four decisions of the report. A trie with compressed paths. A workload taken from a real program. Whether the waiting `join` costs a client that asks for the status first.
