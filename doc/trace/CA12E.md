# Step CA12E: derive translations for deterministic recursion (24 December)

Source: [CA12E](https://github.com/trbarbour/cleap/blob/main/doc/TASK-AGDA-AFTER-488.md#ca12e) (PR 502). Report [`doc/reports/REPORT-CA12E.md`](../reports/REPORT-CA12E.md). Base `358a91a185df26274b9823186eb7c33230a65e7b`. New files only: `agda/clients/CA12E/`, `agda/test/refused/CA12E/`, `agda/ca12e/`, the report and this page. No module of a pending PR is imported.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A proof producer for one certified numeric match whose step allocates no fresh choices, in a private module | `Produce.quietly`, `stepwise`; `Quiet.match⁺`, `match°` | Agda checks each emitted term |
| The accepted syntax | Report, section 2; `Produce.shape`, `term`, `list` | Refused `ThreeArguments`, `MovingArgument` |
| The premises that justify an empty step region, including calls | `Quiet`, `call°` | `Meaning.labels-nothing`, `decides-nothing` |
| Absence of a choice token is insufficient | `Programs.throughOther` | `other-not-quiet`, `step-not-quiet`, `throughOther-not-quiet`; refused `IndirectChoice` |
| A zero test, and a predecessor with a failing arm for zero | `isNought°`, `below°` | Agda |
| The existing `weigh` recursion | `weigh°` | Agda |
| An independently written translation, on an input containing a shared choice | `Compare`: CA4's `weighᵗ`, `less-by-hand` | `weigh-alike`, `less-alike`, `two-ways`; lists written by hand |
| Reject an indirect choice through a callee | `IndirectChoice`, `OrdinaryCertificate` | Neighbour `throughAgain°` |
| Reject a wrong predecessor | `WrongPredecessor` | Neighbour `predecessor°` |
| Reject an altered step | `AlteredStep`, `StrayCall`, `ChoiceInStep` | Neighbours `weighs°`, `endsᵗ`, `endingᵗ` |
| Reject unsupported recursion | `MovingArgument`, `ThreeArguments` | Neighbour `weigh°` |
| Prove the emitted terms against the original lifted bodies | The four equations of `match⁺`, by `refl`; the statements `QuietFor`, `TranslatesFor` | Agda |
| Remaining handwritten obligations, and checking cost | Report, sections 5 and 6 | `agda/ca12e/cost.py` |
| Within one and two arguments; no common generator changes | `Produce.matched`, `list` | The diff |

## Modules

All under `agda/clients/CA12E/`, class **verified core**, options `--safe --cubical-compatible` with `-W error`. The audit's builtins are within CAF2's allowlist, and `Agda.Builtin.Strict` isn't among them. No exclusions, and no executable support.

| Module | Role |
| --- | --- |
| `Quiet` | The premise and the rules |
| `Produce` | The macros. Reflection, as in `Link.Derive` |
| `Programs` | Declarations and the private registry |
| `Derived` | The derived translations |
| `Meaning` | What the premise means, and where it can't hold |
| `Compare` | Against translations written by hand |
| `Neighbours` | Accepted neighbours of the refused files |

## Decisions, and what was rejected

**An empty region, and not a syntactic predicate.** A predicate on source terms could look into callees, since a `call` contains its callee's term. It would need its own proof that it implies an empty region, and that proof would be these rules again. A certificate for each callee also fits how `Link.Derive` works.

**Quiet all through, or in the step alone.** Two macros. One notion wouldn't do: a caller needs to know that the whole callee is quiet, while the rule for recursion asks for this of the step only. `shared` and `ending` are the difference.

**One traversal with a table of rules.** The quiet rules take the same arguments as those of `Link.Places`, though they need no region. So the producer has one traversal for both, and the supplies of callees come out right in both.

**The place of the recursive call is computed, and not searched.** It follows from the source term, because the generator's places do. Trying places until `refl` succeeds would accept `StrayCall` in silence.

**Match with a callee that chooses: refused.** The recursion rule could take a nonempty region for the step. The brief asks for steps that allocate nothing, and the refusal names the callee.

**Pairs given without a registry.** `quietly-for` and `stepwise-for` exist for the controls. Through the registry an altered program is refused before any proof is tried, which would show nothing about the proof.

**Comparison of translations on two queries, and not in general.** A general theorem would say that any two translations of one program send derivations to the same ways. I have neither a proof nor a counterexample.

## Left open

Regions for steps that choose. Any number of arguments. A theorem that the producer is complete for its fragment.
