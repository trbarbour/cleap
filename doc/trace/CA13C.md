# Step CA13C: what a client was given after many releases (24 December)

Source: `doc/TASK-AGDA-PARALLEL-502.md`, CA13C; `doc/REVIEW-AGDA-DURING-502.md` (PR 527). Report `doc/reports/REPORT-CA13C.md`. Starting commit `fc3044219e04c35b14e88c5f5226a5a1c39301d9`. New files only, under `agda/clients/CA13C/` and `agda/test/refused/CA13C/`. The machine of CA11F, the runtime, `check.sh`, `ci.yml`, the inventory and the pin are unchanged. Nothing comes from an open pull request.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A client trace of interleaved resume and collect | `Delivery.Op`, `Trace`, `after`, `releases`; `Policy`, `played` for one that decides as it goes | `Controls.both-sides`, `at-the-end-plays` |
| A ghost history outside the executable state | `Ghost.Ghost`, `follow` | `live-erase`: the state is the client's |
| Identities from derivations, as values can be equal | `Received.label`, `label-sound` | `which`; refused `EqualValues` |
| Which labels are reconstructed; their erasure | All: `history-erase`, `given-erase`, `place-index′` | Accepted |
| Releases, buffer and outstanding work give the bounded answer list | `three-parts`, `from-the-start`; `given-account` with labels | Accepted |
| The status of processed and of outstanding work apart | `processed`, `outstanding`, `status-parts`, `seen-is` | `two-statuses`, `other-statuses` |
| Exactly once after a final drain and collection | `closed`, `settled-search`, `exactly-once`, `exactly-once-all`; `Source.source-once` | `left-once`, `zeros-once`; refused `NotCollected`, `CutIsNotAll` |
| The progress assumption; zero for ever | `Reaches`, `reaches-settles`, `settles-reaches`, `positive-reaches`; `idle-forever` | `now-and-then-given`; refused `ZeroQuota` |
| Two consecutive collects | `second-empty` | `twice` |
| A release at a cut with pending work | | `at-the-cut`, `cut-to-the-end` |
| Equal values across a pause | | `both-sides-given`, `which` |
| A completed run with an empty buffer | `silent` | `still-finished` |
| A control where an old state duplicates delivery | `replay-adds`, `shared` | `again`, `again-labelled`; refused `ReplayedState` |
| The linear-use condition | `replay-right`; report §6 | `again-is-wrong`, `dropped` |
| No claim of crash recovery, unique values or completeness at higher fuel | Report §8 | |

## Roots and audit classes

By `agda/caf2/run.sh roots`. Effective options: `--safe --cubical-compatible` from each module's first line, with `--safe -W error` from the library file.

| Path | Module | Class |
| --- | --- | --- |
| `agda/clients/CA13C/Delivery.agda` | `CA13C.Delivery` | Verified core |
| `agda/clients/CA13C/Ghost.agda` | `CA13C.Ghost` | Verified core |
| `agda/clients/CA13C/Controls.agda` | `CA13C.Controls` | Verified core |
| `agda/clients/CA13C/Source.agda` | `CA13C.Source` | Verified core |

`Delivery`, `Ghost` and `Controls` reach only `Agda.Builtin.Bool`, `Equality`, `List`, `Maybe`, `Nat`, `Sigma` and `Unit`, and `Agda.Primitive`. `Source` also reaches `Agda.Builtin.Char`, `Float`, `Int`, `Reflection`, `String` and `Word`, through the generator's link between a program and its source. Of the pilot, the first three reach `Kics.Base`, `Kics.Bag`, `Kics.Runtime` and modules of CA10B, CA10E, CA11E and CA11F.

Outside both classes: the five files under `agda/test/refused/CA13C/`, which must be refused. There is no executable support, no program with input and output, and no lower-case directory, since nothing needs a driver.

## Decisions, and what was rejected

**A release is a list of its own**, also when it is empty. One joined list would hide how often the client collected.

**The ghost is a second run, and not a field of the state.** A field would be carried by the program, or need erasure annotations and another argument that it isn't used.

**The labelled machine of CA11F is used again.** Labels read off the finished search by place would be shorter. They would then be right by definition, and the machine's own evidence would play no part. That both agree is `label-sound`.

**The status of the work done is computed from each run by itself.** Reading it off the state would make the split true by definition.

**Exactly once is said of the fuel's price at a cut** (CA11E). Without it a cut would allow only "at most once".

**The assumption on quotas is about their sum.** "No quota is zero" is simpler and stronger than needed.

**The condition on the client is shown by what breaks it.** A type that forbids using a state twice needs linear types, which this mode doesn't have. `Policy` avoids the question by not giving out the state.

## Left open

A client module that offers only the policy interface. Several clients of one machine. Another store or order.
