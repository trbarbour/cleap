# Step CA13F: the same binder mistake in both translations (24 December)

Source: [CA13F](../TASK-AGDA-PARALLEL-502.md#ca13f), started on Tim's word of 24 December. Report [`doc/reports/REPORT-CA13F.md`](../reports/REPORT-CA13F.md). Base `fc3044219e04c35b14e88c5f5226a5a1c39301d9` (#500), kept fixed. New files only: `agda/clients/CA13F/`, `agda/test/refused/CA13F/`, `agda/ca13f/`, the report and this page. Nothing was taken from an open branch. No generator, shared example, registry, pin, inventory or CI file is changed.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The intended source of `change` and `redrawn`, written independently | `Spec`, which imports the source language alone | `replay.sh clean` reads Agda's own list of what `Spec`, `Wrong` and `Reference` reach |
| Where each variable comes from | `Spec.Drawn`, `Spec.draws`; as numbers in `Mistaken.change-marks`, `redrawn-marks` | Agda |
| Both uses of y, the returned fields, x reused or drawn afresh | `Spec.guarded`, `change`, `redrawn` | `Reified`; refused `DrawnAfresh` |
| The handwritten terms mean what is intended | `Meaning.change-means`, `redrawn-means`: every t, b, c | Agda, through CA11H's proof |
| Compared at the earliest boundary | `Elaborated`: the host's clauses, before `expandBinds` | `refl` |
| Reified terms against fixed syntax | `Reified`, down to the last callee | `refl`; `termFor` runs the registry's check first |
| The other translation too | `Lifted`: programs with their places, by hand; three draws proved apart | `refl` |
| Observations against independent examples, asymmetric bounds, several fuels | `Observed`: ten rows by hand, and all 1,001 requests of size at most 10 against `Reference` | Agda evaluates them |
| A demand-sensitive control with an unused failing binding | `Binders.ignoring`, beside `asking`, which reads it, and `unread` | All 715 requests of size at most 9; refused `FailureRead` |
| Syntax and observation kept apart | `Mistaken`: `regrouped`, `equal-bounds`, `same-program` | Refused `SilentExchange` |
| Perturb a common binder expansion | Faults `outer-as-inner`, `inlined`, `no-room` | `ca13f/replay.sh` |
| Swap variables of one type | Faults `exchanged`, `bounds-exchanged` | `ca13f/replay.sh` |
| Sharing replaced by a fresh draw | Fault `redrawn-nested` | `ca13f/replay.sh` |
| A mutation that is rejected: the diagnostic, and a well-typed one | `redrawn` and `redrawn-unmarked`, then `redrawn-nested`; `no-room`, then `inlined` | `ca13f/replay.sh` |
| Which existing checks still pass | `ca13f/survey.sh`, 350 files for each of five faults | `ca13f/recorded/` |
| The first separating observation | `Mistaken`, section "What a client sees" | Agda; again on each faulty copy by the probe in its patch |
| Private regression cases | `Mistaken`, eleven declarations; `Wrong`, their terms by hand | Agda |

## Roots

The classes are those of [ARCHITECTURE.md](../ARCHITECTURE.md#agda-audit-classes-and-strictness).

**Verified core**, all twelve modules under `agda/clients/CA13F/`: `Spec`, `Wrong`, `Reference`, `Look`, `Requests`, `Elaborated`, `Reified`, `Lifted`, `Meaning`, `Observed`, `Binders`, `Mistaken`. Each has the header `--safe --cubical-compatible` and is checked with `-W error`. `agda/caf2/run.sh roots` accepts all twelve together (exit 0, 4 minutes). They reach 55 project modules, and of Agda's own `Bool Char Equality Float Int List Maybe Nat Reflection Sigma String Unit Word` and `Agda.Primitive`, all on the core's list. None is excluded.

**Executable support:** none. Nothing is compiled and nothing is timed.

**Outside both classes:** the four refusals, which must fail; and the five probes, which are accepted on a copy with their fault only. They were files in `agda/ca13f/probes/`. CA11J, change 7, put each into the patch of its fault in `agda/ca13f/faults/`, since the audit has no kind for a safe module that the study itself doesn't have.

## Decisions, and what was rejected

**Three boundaries, not one.** The brief asks for the earliest accessible one. That is the host's elaborated clause, and it can't show a fault of `expandBinds`, which comes later. It shows that a later difference isn't the declaration's. So all three stay.

**Programs with their places.** `shareᴸ` disappears by computation, so an equation between lifted programs can't show a `bind`. It shows the place of each draw, and equal places are one draw. `outer-inner`, `extra-inner` and `extra-outer` add that different places share no choice.

**No reader of my own.** A third translation from declarations could repeat the mistake a third time. A term written by hand can be wrong too, and `Meaning` checks it against inequalities and an equation.

**Mistakes written as declarations.** With the right generator they give the terms and programs that a faulty one gives for `change`. So the observations that separate them are regression cases in the normal check, and need no faulty copy.

**The arithmetic knows prices and not searches.** `Reference` adds up the open choices that lead to a pair. It imports lists and numbers only.
