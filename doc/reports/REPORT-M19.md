# Report: step M19 (a "no result" confirmed without repeating the search)

24 December 2026 · brief: `doc/TASK-LEAN-AFTER-476.md`, M19 · base: main c524fd6, brought up to 79a7bbc · theory: `Cleap/Bridge/M19Cert.lean` · command: `M19Confirm.lean` · clients: `M19Client.lean` · tests: `Cleap/Tests/M19Tests.lean`, `Cleap/Bridge/E5Fixtures/Confirm.lean` · measurement: `scripts/m19` · trace: `doc/trace/M19.md`

**Yes, for "there is no result" and for "this value is no result". No, for what `#logic_neg_show` says today.** Its status names the certificate that the table returns, and that is a statement about the search. So the present command keeps its replay. An experimental command beside it, `#logic_neg_confirm`, proves the exclusion from the certificate alone and says that it claims no more.

**The kernel's part falls from as much as a minute to 11 to 41 ms** on every success measured, and the time no longer depends on how the certificate was found. For A:1813 it falls from 55 s to 32 ms.

**A correction on the way: `REPORT-M14` gives too small a cost for the replay.** Its figures are for the search of the rule `freeN` alone. A reply runs the whole table. For A:1813 that is 55 s, where the rule alone takes 2.2 s (section 4).

Nothing in production is changed: neither the generator, the search, the tables, `addGenTheorem` nor any existing pin. Whether to adopt the command is Tim's decision (section 6).

## 1. Which statement needs the search

| Statement | Needs the search? | Why |
| --- | --- | --- |
| `#logic_neg_show`: the reply's status is "certified by `c`", or "no result, by `c`" | **yes** | It implies that the table's checker returns `c` (`check_of_certified`, `absent_of_status`) |
| `c` is the first certificate | **yes** | `first_iff`: the search of every earlier rule returns nothing, and that of `c`'s own rule returns `c` |
| The list of the rules that apply is complete; no rule applies; no certificate was found | **yes** | Each is about rules without a certificate. One certificate says nothing about them |
| The rule is enabled, and the value is excluded | no | `Enabled.excl`, from a checked certificate and `Total v` |
| There is no result at all | no | `AbsentBy.of`, from a checked certificate whose scope is "no result" |
| `negSound` and `negCoversRules` of `#logic_neg_table` | no | They hold for every certificate, and their proofs run no search |

**The strongest statement from a certificate alone** is `ExcludedBy tbl ρ e v w` or `AbsentBy tbl ρ e w`: the rule of `w` is enabled in `tbl`, `w` checks for this request, and the exclusion holds. About the status it gives only this: "certified" by some certificate, or "no certificate found", but never "no rule applies" (`Enabled.status`, for a value without a supplied refutation or a witness).

**The type of an answer doesn't promise the first certificate.** `AbsentBy.answer` builds an answer of the command's own type from any valid certificate, and its status shows that one. `same_type` has two answers to one request of `raised` with different certificates. The promise lies only in the equation about `q.replyAny …`, which is what the kernel confirms by replay. The command drops that proof afterwards and leaves no theorem.

**A statement in between exists, and I didn't build it.** By `first_iff` only the rules up to that of `c` have to be searched. That saves nothing where the costly rule comes first, as in most tables here.

## 2. What is trusted, and what comes from outside

The command reads the *type* of the answer it is given. The type names the table, the query and the request. The kernel then builds the rest from these.

| Input | Where it comes from |
| --- | --- |
| Enabled rules | `q.negTable`; `confirm` decides that the rule of the evidence is among them |
| Environment and value; that the value is total | the request (`req.input`, `req.v`, `req.obs`) |
| Term, row order, dimensions, signs | `q.negQuery.body`; the rows are built again by the check, and nothing in the evidence is a row |
| Scope | the certificate's own, `libXV.scope`; it must be "no result" for a request about every value |
| **From outside, untrusted** | the evidence: a certificate, or multipliers with the value's equation (step M15) |

Without `by`, the finder of step M14 proposes the evidence. It runs as an ordinary program, outside the kernel, on numbers that `Meta` reads from the request. A wrong proposal fails the check like any other. No proof uses native evaluation.

**Still trusted:** Lean's kernel with `propext` and `Quot.sound`; and that `q.negQuery.body` is the query as written, which the generator's graph and `negSound` establish, as for `#logic_neg_show`.

## 3. The controls

| Changed | Result | Evidence in `M19Tests` |
| --- | --- | --- |
| Nothing: one guard certificate; one value | proved | `round3.given`, `round3.found`, `round3_none`; `pinned.not1`, `pinned_one` |
| The value | refused at 0, which is a result; accepted at 2, where it checks again | `other_value`. At 0 nothing at all passes (`pinned_zero`) |
| The environment | accepted for the bounds 0 and 1, refused for 2 | `other_environment` |
| The table | refused: the rule isn't enabled | `other_table` |
| A guard's constant | refused | `other_guard` |
| Stale evidence, from before a guard was added | refused: five rows, four multipliers | `other_guard` |
| The root | refused, whether the table has the rule or not | `other_root` |
| Multipliers: short, long, negative for an inequality, another sum, other unknowns | refused, each with its reason; twice the right ones are accepted | `other_multipliers` |
| A negative multiplier for an equation | accepted | `equation.none` |
| The scope | evidence about one value is refused for "any result" | `other_scope` |
| A theorem used for another query | refused by its type | the `example` after `pinned2.not1` |
| A valid certificate of a later rule | proved, and shown not to be the reply | `not_first`: the sum of the guards is the reply of `summed` and not that of `raised` |
| A request for the complete list | refused by the command | `not_all` lists the three rules that apply |
| A miss | nothing is claimed | `control` has no result, `pinned` at 0 has one, and the messages say the same |

**A failure leaves nothing.** The fixture injects a kernel failure after the command's work and one after its theorem. Each leaves no declaration and no entry, and the retry under the same name adds two: the theorem, which is recorded as a generated proof, and Lean's auxiliary lemma with the computation. A refused certificate leaves nothing either.

**Two kinds of certificate are checked by a small search of their own.** `valueClash g us` and `guardsClash g us` are defined by what one fixed step of raising returns, so checking them runs that step. It isn't the table's search, and it cost 24 ms for `both`.

## 4. Search replay against the check

Medians of three runs, in ms, one process at a time on 4 cores. The systems are those of `scripts/m14`, with the search of the table and then the finder of step M14. The others are queries of the library.

| Request | Whole search, kernel | Rule `freeN` alone, kernel | Certificate, kernel | Its rows read by `Meta` | Finder, interpreted |
| --- | --- | --- | --- | --- | --- |
| A:1813 | 55,110 | 2,172 | **32** | 105 | 10.0 |
| E:7495 | 4,458 | 2,348 | **28** | 99 | 7.5 |
| E:5951 | 13,578 | 8,931 | **41** | 192 | 18.6 |
| E:1362, whose table finds another certificate first | 1,949 | 4,021 | **36** | 116 | 8.9 |
| `gapSum` | 1,779 | 38 | **21** | 36 | 0.5 |
| `equation` | 513 | 455 | **20** | 26 | 1.9 |
| `both` | 237 | 240 | **17** | 20 | 0.8 |
| `round3` | 3,450 | 626 | **25** | 36 | 1.8 |
| `summed` | 22 | 23 | **11** | 14 | 0.3 |
| **Misses:** A:64 | 1,507 | 813 | nothing to check | 80 | 2.8 |
| E:3786 | 14,168 | 7,855 | nothing to check | 203 | 23.5 |
| `control` | 220 | 2,149 | no sum | 40 | 7.3 |

The finder runs in Lean's interpreter here, as it does for a user. The elimination of `REPORT-M14` is natively compiled, so its times are smaller.

**The present command** reads the status with `Meta` and then replays the search in the kernel. Its own certificate, checked alone:

| Query | `Meta` reads the status | Kernel confirms the status | Kernel checks that certificate alone |
| --- | --- | --- | --- |
| `gapSum` | 2,110 | 1,814 | 22 |
| `equation` | 752 | 652 | 25 |
| `both` | 338 | 281 | 24 |
| `control` | 349 | 355 | 48 |
| `summed` | 60 | 41 | 10 |
| `round3` | 3,775, unanswered | – | – (the sum: 25) |
| `pinned` at 1 | 4,348, unanswered | – | – (the sum with the equation: 34) |

- **A miss gains nothing and proves nothing.** Only the replay can show that the table has no certificate. The finder's miss costs little, but it is no statement about the request.
- **A certificate that is refused** costs 9 to 22 ms in the kernel.
- **The gain is smallest where the first rule succeeds at once**: a factor of two for `summed`.

## 5. Size and registration

| | A:1813 | E:5951 | `gapSum` | `pinned` at 1 |
| --- | --- | --- | --- | --- |
| Before the kernel: `Meta.check` and the comparison of the statement (ms) | 1.2 | 0.9 | 0.4 | 0.3 |
| The same with the computation inside the theorem | 49.8 | 62.3 | 39.3 | not measured |
| Nodes of the lemma and the theorem, without sharing | 644 | 982 | 90 | 120 |
| The same with sharing | 428 | 639 | 75 | 96 |
| Nodes for the replay of the whole search, without and with sharing | 1,315 and 453 | 1,991 and 662 | 3,271 and 208 | not measured |

**The computation should be a lemma of its own.** `addGenTheorem` checks each proof with `Meta` before the kernel sees it. With the computation inside the theorem `Meta` evaluates it too, more slowly than the kernel, and the statement is written twice. As a lemma, which is what `decide +kernel` makes, only the kernel evaluates it. This needs no change to `addGenTheorem`.

With sharing the two kinds of proof are of similar size, since both are one reduction. Without it, a replay writes out what the search compares. What differs is the kernel's work.

The theorem's type names the evidence, for example:

```
round3.found : AbsentBy round3.negTable round3.input.env round3.negQuery.body (.rule (.inl (.freeN 4 [1, 1, 1])))
```

## 6. Recommendation

| Command | Can it use the check alone? |
| --- | --- |
| `#logic_neg_show` | **No, as long as it reports the table's reply.** Keep the replay |
| `#logic_neg_table` | Nothing to gain. It runs no search in the kernel |
| A command that states an exclusion, as `#logic_neg_confirm` does | **Yes.** It also leaves a theorem that a user can apply, which `#logic_neg_show` doesn't |

**I recommend adopting the second command beside the first**, as the way to use the finders of steps M14 and M15. They then change no table, no order of rules and no claim of exactness, and their search costs the kernel nothing. For tables that stay open this answers P3 of `REPORT-M14`.

**The present command already takes such a theorem**, unchanged: supplied with a request for a value as `direct`, it makes `pinned` at 1 "excluded". It runs its search all the same, and it can't name the evidence.

**What has to be decided before adoption:** the name; whether its message, that nothing is claimed about the table's reply, is clear enough; and whether the module joins the library, where it would need the finder and the sum of the two steps there too.

## 7. Choices, and differences from the brief

- **The statement names the evidence and no reply.** An answer of the command's type was possible (`AbsentBy.answer`). I decided against it, since a reader would take its status for the table's reply.
- **The rule must be enabled**, though an exclusion holds without that. Otherwise a table would no longer say which rules a proof may use.
- **A sum with the value's equation needs `valueClash`** in the table. That is the root which `REPORT-M15` proposes for it.
- **A refusal doesn't search on.** Supplied evidence is checked, and no other is tried in its place.
- **Small changes to shared files**: the test module in `CleapTests.lean`, and in the two modules that `scripts/gen-e3-company.py` writes from it; and the command in `exampleGeneratorModules`, `singleDeclarationGenerators` and `injectionPoints`, as CR1 and CA1 of `doc/CHECKS.md` require of a command that emits a theorem. The fixture is under `E5Fixtures/`, and not named `M19*`, for the same reason.
- **E:1362 was meant as a success of the finder.** The table answers it first, with another certificate. I kept it: it is a valid certificate that loses priority, among the generated systems.

## 8. Kinds of evidence, and checks

| Kind | What |
| --- | --- |
| Proved for all requests | `check_of_certified`, `absent_of_status`, `first_iff`, `Enabled.excl`, `Enabled.status`, `Enabled.answer_status`, `ExcludedBy.of`, `AbsentBy.of`, `confirm_of_check`, `confirm_of_derives`, `refusal?_none` |
| Finite controls, by the kernel | `M19Tests`, the fixture |
| External calculation | the finder's proposals; each is checked again |
| Measured on one machine | sections 4 and 5: 12 requests and one value, chosen and not sampled |

**Run locally**, all with exit code 0, on Lean 4.36.0: `lake build --wfail`; `lake test`; `lake exe coverage --repin`, then `lake exe coverage`; `lake exe inventory --write`, then `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`. The measurement: `scripts/m19/run.sh DIR 3`, eight minutes. The new pins are those of the new modules; no existing pin changed. Also `scripts/test-checks.sh c` and the parts of `b` but one, which needs `zstd` and passes in CI. The first run in CI found a field name that reads like an unlisted reader of constants, and the two generated modules; both are corrected. **Left to CI:** `scripts/test-checks.sh a`, and the self-tests and type check of the integration scripts, none of which this step touches.

**Open:** adoption (section 6). The costs of a large sample, since the 12 requests here were chosen.
