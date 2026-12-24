# Report: step CA14A (when a cut hides failures only)

24 December 2026 · Claude for Timothy Barbour · Brief [CA14A](../TASK-AGDA-AFTER-528.md#ca14a) · Review [through #553](../REVIEW-AGDA-THROUGH-553.md) · Trace [`doc/trace/CA14A.md`](../trace/CA14A.md) · Baseline `996a0f86` · Sources [`agda/clients/CA14A/`](../../agda/clients/CA14A), [`agda/test/refused/CA14A/`](../../agda/test/refused/CA14A), [`agda/ca14a/`](../../agda/ca14a)

## 1. Answer

**A cut hides failures only, exactly when no subtree that still waits has a success under the decisions made on the way to it.** That sentence is the certificate, `Harmless`. It is a proposition about the items that CA12A's search really holds.

**With it, the list of answers is final, and without it, it isn't.** If the certificate holds, every further resume returns the same list. If every further resume returns the same list, the certificate holds. New answers are counted by position, so a second copy of an old answer counts as new.

**The certificate doesn't make the search exhausted.** The status stays `cut`, and the search may still have failures to walk through.

**Finding the certificate can cost as much as finishing the search.** It is cheap only when whoever built the tree supplies it: a law for the whole family, or a bound on what a success costs. Watching the search stay silent is no evidence, however long it lasts.

All of this is proved for every finite tree and any decisions made before the search, in the verified core. Nothing was compiled or timed.

## 2. The certificate

`Barren δ t` says that `t` has no derivation from the decisions `δ`, for any value. `Harmless F` asks this of every item of the layer `F`, each with its own decisions. The decision that led into a waiting child is already among them.

A client can hold one of two things (`Settled`):

| Case | Meaning |
| --- | --- |
| `at-the-end` | Nothing waits. The search is exhausted |
| `failures-only` | Something waits, and the certificate holds. The search is cut |

Both give the certificate, and the certificate gives one of them. In the second case there really is a failing path behind the cut (`hidden-failure`), and every path behind it fails (`only-failures`).

`Harmless.agda` needs only the runtime and the layers. A client that receives evidence depends on none of the proofs.

## 3. What is proved

`F` is any layer, `s` any state of the search, and `Left f δ t` what waits after budget `f`.

| Statement | Names |
| --- | --- |
| `Harmless F` holds exactly when no budget returns a position from `F` | `harmless→silent`, `silent→harmless` |
| `Harmless (waiting s)` holds exactly when `resume g s` has the list of `s` for every `g` | `harmless→final`, `final→harmless` |
| Any row of resumes keeps the list, and the certificate stays valid | `all-final`, `lasts` |
| It holds at budget `f` exactly when all budgets above `f` give the same list | `same-ranked`, `same-ranked⁻` |
| It holds at `f` exactly when every success costs at most `f` | `harmless→paid`, `paid→harmless` |
| It holds at `f` exactly when CA12B's `by-prices` is at most `f` | `harmless→by-prices`, `by-prices→harmless` |
| With it, the positions returned correspond one to one to all derivations of the tree | `all-returned` |
| With it, the depth-first search of `Kics.Runtime` has its final list at `f` too | `same-searched` |
| `resume 0` after budget `f` adds the successes of price `f + 1`, and only those | `next-unit`, `next-unit⁻` |

**Why copies can't get lost.** The converse works on the list itself: if appending changes nothing, nothing was appended. It then finds the position of any derivation that still waits, at its own cost (`arrives`).

**One budget is enough for the converse.** `bound F` is the greatest `need` of a waiting item. A layer that is silent there is silent for ever (`one-budget`). `harmless?` decides the certificate for any layer. Both walk the waiting subtrees completely. They are in `Bound.agda`, and neither the search nor `Harmless.agda` or `Stable.agda` uses them.

## 4. Cheaper evidence

`Cheap.agda` has laws that a client can use without a search.

| Evidence | Name |
| --- | --- |
| `fail` never succeeds. A choice doesn't if neither side does | `never-fail`, `never-choice` |
| A choice that was decided on the way in needs evidence for one side | `barren-decided` |
| A sequence fails if its first part does, or if the rest fails after each success of the first | `barren-first`, `barren-rest` |
| Evidence for each waiting item gives the certificate | `all-never` |
| A bound on the price of every success, proved from the source program | `paid→harmless` |

**An example without limit.** CA12B's `gap k` has one success of price 1 beside a complete tree of failures of height k. One short proof by induction covers every k (`gap-settled`): the answers are final at budget 1, while the search ends only at k + 1.

**What isn't evidence.** `spine k` returns nothing for k further units and then succeeds, for every k (`silence-is-no-evidence`). So no fixed number of silent resumes is enough.

## 5. Controls

| Case | At the cut | Later |
| --- | --- | --- |
| `ended`: nothing waits | `[7]`, exhausted | |
| `wasted`: a success, then failures only | `[7]`, cut at 1, certificate holds | `[7]` at every budget; still cut at 2, exhausted at 3 |
| `twin`: a delayed second 7 | `[7]`, cut at 1, no certificate | `[7,7]`. As sets the answers never change (`twin-as-set`) |
| `again`: a key asked for again below itself | At 0, one subtree waits twice. Entered from the left it is barren, from the right it holds 5 | `resume 0` returns 5: a decided key costs nothing |
| `later`: successes of price 1 and 3 | `[7]`, cut at 1 and 2, no certificate at either | After budget 1, `resume 0` adds nothing and `resume 1` adds 8. After budget 2, `resume 0` adds it |

Without its decisions, the left copy in `again` would look harmful (`again-forgotten`).

Five refused files each have an accepted twin before the refused line: `EvidenceIsNotTheEnd`, `DelayedCopy`, `OtherDecision`, `OneQuietUnit`, `ResumeByOne`.

## 6. Comparison with an independent account

`agda/ca14a/evidence.py` lists the paths of a tree with their ends, and groups the ones that are too dear by the place where they pass the budget. It knows no layers and no resuming. Agda computes the same by `refl`: the verdict for each waiting subtree and for the cut, the bound, and what each larger budget adds.

The samples are 120 random trees from fixed seeds: the 60 of CA11E's landed script, and 60 that fail more often. That is 1,821 equations at every budget up to the end of each tree. Of the 266 cuts, 38 hide failures only. At 137 more, some of the waiting subtrees are harmless and others aren't.

Three tempting rules were tried in place of the certificate. Agda refused each on a small tree:

| Rule | Wrong at |
| --- | ---: |
| No new value is to come | 14 of 266 cuts |
| The next unit brings nothing | 91 of 266 cuts |
| The decisions on the way in are left out | 11 of 266 cuts, 73 of 776 waiting subtrees |

The first two claim too much. The third refuses certificates that hold.

## 7. Trust and limits

All five modules are **verified core** ([Architecture](../ARCHITECTURE.md#agda-audit-classes-and-strictness)). There is no executable support, and none reaches `Agda.Builtin.Strict`. Each was checked as a root from no interface files, in a copy without the Cubical library.

| Root | Our modules reached | Builtin modules |
| --- | ---: | ---: |
| `Harmless` | 5 | 8 |
| `Stable` | 14 | 8 |
| `Bound` | 18 | 8 |
| `Controls` | 19 | 8 |
| `Cheap` | 30 | 8 |

Each has exactly the options `--safe --cubical-compatible`, with warnings as errors. There is no postulate and no new assumption. The module of equations that the script writes into its copy is a test outside both classes.

- **Finite trees only.** For a tree without end, `bound` need not exist.
- **The certificate is a proof**, and the search doesn't produce it. A client passes it beside the state.
- **Order between the two searches:** each keeps its own list. They have the same occurrences, but not always in the same order (CA12A).
- **No claim about time.** That `harmless?` walks everything is read off its definition, not measured.

## 8. Reproducing this

- The replay: `nix-shell agda/toolchain.nix --run 'python3 agda/ca14a/evidence.py'`, about a minute. CI doesn't run it.
- The audit of the roots: `agda/caf2/run.sh roots` with `clients/CA14A/` and each of `Harmless.agda`, `Stable.agda`, `Bound.agda`, `Cheap.agda`, `Controls.agda`.
- The whole pilot check: `agda/scripts/check.sh`.
- The smallest witness: `Controls.wasted-always`. The control beside it: `Controls.twin-harmful`.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged.

## 9. Recommendation

1. **Accept the certificate as the meaning of "this cut hides failures only".** It is exact, so a weaker rule would be wrong somewhere.
2. **Keep the status `cut`.** A client that wants to stop early should ask for `Settled`, and never have the search report `exhausted`.
3. **Add nothing to the search.** Use the certificate where the author of a query can bound the price of its successes, or prove that a guard rejects a whole family.

No decision of Tim's is needed for this step to land.
