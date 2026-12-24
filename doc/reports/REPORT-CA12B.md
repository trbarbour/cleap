# Report: step CA12B (failing paths and the end of a search)

24 December 2026 · Claude for Timothy Barbour · Brief [CA12B](../TASK-AGDA-AFTER-488.md#ca12b) · Review [through #488](../REVIEW-AGDA-THROUGH-488.md) · Trace [`doc/trace/CA12B.md`](../trace/CA12B.md) · Base `358a91a1` · Sources [`agda/clients/CA12B/`](../../agda/clients/CA12B), [`agda/test/refused/CA12B/`](../../agda/test/refused/CA12B), [`agda/ca12b/`](../../agda/ca12b)

## 1. Answer

**`need` is the greatest number of open choices on any path that a search can follow to its end, failing paths included.** Some path always has that number, also in a tree where everything fails. This is proved for every finite tree and any decisions made before the search.

**The greatest price of a success may replace `need` exactly when no failing path is deeper than it.** Without any success the number is taken to be 0. It is then right only for a tree that fails without a new choice.

**For every budget there is a checked verdict of three kinds:** the search is exhausted, an answer is missed, or only failures are missed. The last two carry the path that was missed. In the third case the list is proved complete, although the search reports a cut.

Everything is proved in the compatible core. The scheduler, the source syntax and all shared modules are unchanged.

## 2. The smallest example

`Controls.beside` is `choice a (ret 7) (choice b fail fail)`: a success beside two deeper failures.

| Budget | `Runtime.search` | Verdict | Path that is missed |
| --- | --- | --- | --- |
| 0 | no answers, cut | an answer is missed | left at `a`, to 7 |
| 1 | 7, cut | only failures are missed | right at `a`, right at `b` |
| 2 | 7, exhausted | all is covered | none |

The dearest success costs 1 and the tree needs 2.

## 3. Paths

`Paths.Terminal δ t` is the type of paths through `t` that agree with the decisions `δ`. A choice that is already decided has one way on. Its other side has no path, whatever it would cost. A path ends in a returned value or in failure (`end`), and `fresh` counts the choices that were open when it met them. `asked` lists what was decided there, and its length is `fresh`.

| Statement | Name |
| --- | --- |
| Derivations of `v` correspond one to one to the paths that return `v` | `successes` |
| The number of open choices on that path is CA11E's price | `fresh-price`, `price-fresh` |

## 4. `need` is their maximum

| Statement | Name in `Greatest` |
| --- | --- |
| No path has more open choices than `need` | `fresh≤need` |
| This path has as many | `deepest`, `deepest-need` |
| No other number is a bound that a path attains | `need-determined` |

`most` computes the greatest number over the paths with a wanted kind of end, by recursion on the tree. It makes no list of paths or answers. `most-greatest` proves it for any kind of end. The dearest success and the deepest failure are two instances, and `need` is the instance that wants every path.

## 5. When prices are enough

`by-prices δ t` is the greatest price of a success, or 0 when there is none. A threshold is `Finishing` when the search is exhausted at exactly the budgets from that number on. `need` is the only such number (`finishing-need`).

**Sufficient and necessary:** `by-prices` is `Finishing` if and only if every failing path has at most `by-prices` open choices (`sufficient`, `necessary`). There are two equivalent forms.

- Two computed numbers are compared: the deepest failure, or 0, is at most `by-prices` (`compared→within`, `within→compared`).
- In a tree with a success, each failing path has a success at least as dear (`within→matched`, `matched→within`).

In particular prices are enough where no path fails. In every tree `need` is the greater of `by-prices` and the deepest failure (`need-both`), so `by-prices` never exceeds it.

**The empty convention.** Without a success, 0 is right exactly when `need` is 0 (`barren-finishing` and its converse). No other fixed number would do better: `no-convention` has two trees without a success that need 0 and 2. `dearest-success` itself returns `nothing` there, so a client can keep the case apart.

**What can't be mended from the answers.** `short` is `choice a (ret 7) fail`. It gives the same list as `beside` at every budget, and is exhausted at 1 where `beside` is cut. So no rule that sees the budget and the list can give the status (`no-rule-for-the-list`). Nor does it help to add a constant: `gap k` has its only success at price 1 and needs k + 1, for every k (`gap-by-prices`, `gap-need`).

## 6. The diagnosis

`Diagnosis.diagnose n δ t` returns one of these, with its evidence.

| Verdict | Evidence |
| --- | --- |
| `all-covered` | `Runtime.search` is exhausted at `n` |
| `misses-answer` | A derivation that costs more than `n`, and the proof that no position in the list is that derivation |
| `misses-failures` | A failing path with more than `n` open choices, and the correspondence between the list and all derivations |

A path with more than `n` open choices exists exactly when the search is cut (`missed→cut`, `covered-or-missed`). `paid-complete` gives CA8's correspondence at a cut, once the dearest success is paid for. Before, only an exhausted result gave it.

**This is no shortcut.** The verdict looks at every reachable part of the tree, as a search with enough fuel does. It explains a cut after the fact. A bounded search can't know that only failures are left.

## 7. The other controls

| Case | Result | Name |
| --- | --- | --- |
| An expensive branch below a decided key | The tree needs 1 and its height is 4. With the key decided before the search it needs 0 | `below-numbers`, `before` |
| The same branch where it can be reached | It needs 2, or 1 when its first key was decided before | `expensive-numbers` |
| Failure at the root | Needs 0, and is exhausted at 0 | `root-numbers`, `root-finishing` |
| Only failures | Needs 2; the deepest path is shown | `barren-numbers`, `barren-deepest` |
| Success and failure equally deep | Prices are enough | `even-finishing` |

Six refused files each have an accepted twin: `PaidIsNotFinished`, `DecidedSide`, `MissedAtEnough`, `SuccessIsNoFailure`, `EmptyIsNotZero`, `PaidTwice`.

## 8. Comparison with an independent account

`agda/ca12b/thresholds.py` lists all paths from the root to a leaf and keeps those that decide no key in two ways. Agda's definitions never enter the other side of a decided key, so the two get their paths differently. For 120 random trees from a fixed seed Agda computes the same three numbers. At every budget up to `need + 1` it also computes the same search result, verdict and missed path. These are 1,076 equations, accepted by `refl`.

Of the 120 trees, 99 have a side that can't be reached, 28 have no success, and 12 have a failure deeper than each success. In 95 the prices are enough.

Three wrong accounts must be refused, and were: a key met again is counted twice, the other side of a decided key is a path, failing paths are left out.

## 9. Trust and limits

- **Machine-checked:** every named statement above. The five modules are verified core by `agda/caf2/run.sh roots`. There is no executable support, no `Agda.Builtin.Strict` and no postulate. What is trusted is Agda's checker with the builtins in the trace.
- **Observed:** the comparison of section 8. It tests that the definitions say what they should. It proves nothing beyond its trees.
- **Finite trees only**, with fuel that counts open choices on a path.
- **The statements are about trees.** No generated program was diagnosed, and nothing carries a failing path back to the source program. `Derivation` has a source counterpart from CA8; failing paths have none yet.
- **Nothing was timed or compiled.** The cost remark in section 6 is an argument from the recursion.
- **The status is that of the left-first `Runtime.search`.** Another scheduler has to prove its own status against `need`.

## 10. Reproducing this

- The comparison: `nix-shell agda/toolchain.nix --run 'python3 agda/ca12b/thresholds.py'`, about half a minute. CI doesn't run it.
- The audit: `agda/caf2/run.sh roots clients/CA12B/Paths.agda clients/CA12B/Greatest.agda clients/CA12B/Threshold.agda clients/CA12B/Diagnosis.agda clients/CA12B/Controls.agda`.
- The pilot's check: `agda/scripts/check.sh`. It found the new group and its refusals without a change to any list.
- Versions: Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. The tested revision and its CI run are named in the pull request.

## 11. Recommendation

1. **Keep `cut` as it is in the runtime.** A cut that misses only failures is still a cut, and only `need` or an empty frontier shows the end.
2. **Use `by-prices` as a finishing budget only with a proof of the condition**, in either form of section 5. Without that proof use `need`.
3. **Next decision, for the review after CA12:** should a layered search (CA12A) report "no success left" apart from "exhausted"? It would need evidence about its deferred parts, such as a proof that they only fail. `misses-failures` says what that evidence has to give a client.

No decision of Tim's is needed for this step to land.
