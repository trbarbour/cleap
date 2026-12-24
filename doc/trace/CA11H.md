# Step CA11H: a bounded change-making query (24 December)

Source: `doc/TASK-AGDA-AFTER-474.md`, CA11H (PR 476), started on Tim's word of 24 December. Report `doc/reports/REPORT-CA11H.md`. Started on `c524fd6a`, rebased on `fed85041` (PR 481). Code only in `agda/clients/CA11H/`, `agda/test/refused/CA11H/` and `agda/ca11h/`. No shared file, generator, registry, pin or CI file is changed.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| At most b ones and c twos that pay t; (x, y) with x ≤ b, y ≤ c, x + 2y = t | `Workload.change`; `Exact.change-yields`, `once` | Every t, b, c |
| Each count drawn once, shared by test and result | Two `bind`s in `change` | `redrawn-yields` for the contrast |
| A failing guard | `less`, `minus`, `settled` | `Closed.closed` |
| The supported fragment, a private registry | `coin-links`, on top of `links` | The generator accepts it; `FailedPair`, `MatchesBoth` show its limits |
| Several variable inputs, or the remaining gap | All three are variable (`Linked.three-numbers`) | No gap |
| A generated instance linked to its source; a certificate at any fuel | `Linked.translated`, `Linked.certified` | Every t, b, c and fuel |
| Integer solutions enumerated without either search | `solutions` in `ca11h/run.py` | Every target up to b + 2c + 1, for b, c ≤ 3 |
| Exhausted bags, multiplicities, an impossible target | `found`, `once`, `too-much`, `nothing-found` | `run.py check`; `vectors.txt` |
| A separate path model for cuts | `paths` and `price` in `run.py`; `Closed.expected` | 1,303 cases on four engines; `ShortOnFuel` |
| A guard that redraws x can emit an invalid pair | `redrawn`; `invalid`, `never-invalid`, `no-translation` | `RedrawnForShared`, `UnmarkedRedraw` |
| Feasible, impossible, sparse, early success, on four engines | `points` in `run.py` | `recorded/samples.csv` |
| Failure and decision counts; first answer or absence; status; full consumption | `Counts`; the demands `1`, `s`, `v`, `r` | `met` in `run.py` |
| Direct enumeration as a baseline, labelled | `Direct.direct` | `Exact.found`: the same list |
| What a user must prove or trust | Report, section 6 | `Lenient`: the link doesn't check the intention |
| Common brief: roots, modes, exclusions | `caf2/run.sh roots` | Below |

## Roots

The classes are those of [ARCHITECTURE.md](../ARCHITECTURE.md#agda-audit-classes-and-strictness), after PR 481.

**Verified core.** `agda/caf2/run.sh roots` accepts these seven roots together (exit 0): `Workload`, `Linked`, `Closed`, `Direct`, `Exact`, `Engines`, `Lenient`. They reach 79 project modules, each safe and Cubical-compatible, and of Agda's own `Bool Char Equality Float Int List Maybe Nat Reflection Sigma String Unit Word` and `Agda.Primitive`. No executable support is among them.

**Executable support**, reviewed by hand until CAF3 is there:

| Module | Its imports from the project | Builtins that it reaches | Verdict of CAF2 as if it were core |
| --- | --- | --- | --- |
| `Counts` | Core: `Kics.Base`, `Kics.Runtime` | Nothing outside the core's list | Accepted. It is support by its role: it counts, and nothing is proved of it |
| `Program` | Core: `Kics`, `Meaning.Demand`, `CA10J.Searches`, `CA11H.Workload`, `CA11H.Direct`. Support: `Asking`, `CA10F.Program`, `Counts` | The core's list and `Strict` | Refused (exit 1) for `Agda.Builtin.Strict` alone, as it should be |

`Strict` comes in through `CA10F.Program.totals`, which forces the count and the sum for the demand `v`. The demands `1` and `s` don't call it. Both modules have the header `--safe --cubical-compatible`.

**Outside both classes:** `agda/ca11h/Main.agda`, with the one postulate, for input and output; and the six refusals.

## Decisions

**The guard subtracts.** An equality test matches on two arguments, which the generator refuses. A subtraction that fails needs one match, and rejects overpayment by itself. Counting both numbers down would be cheaper, and is refused too, since a recursive call must leave the other arguments unchanged.

**A rejected pair fails in both fields**, so that no observer of one field can see it.

**The sum is `x + (y + y)`**, as the brief writes it. The guard then asks for x before y, and reads y twice.

**CA10F's walk and its lemmas about one draw are imported.** They are about any program that asks for its argument first. New here is the arithmetic of the guard, which depends on no identity.

**The certificate and the intention are separate modules**, `Linked` and `Exact`, and `Lenient` shows why both are needed.

**The status is priced over all paths**, failures included. Prices of answers alone give the wrong status here.

**A proof at concrete numbers can exhaust the checker's memory.** `never-invalid` did so when it used `with` on the correspondence. A helper about `Pays` avoids normalising the search.

## Left open

Pruning: a guard that gives up before y is drawn. The proposed extensions of `derive`. The joint comparison with CA11C's store under CA11B's demands.
