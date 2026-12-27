# Report: step CA27B (when one path asks for every key)

27 December 2026 · Claude for Timothy Barbour · Brief [CA27B](https://github.com/trbarbour/cleap/pull/1016) · Builds on [CA19F](REPORT-CA19F.md), [CA20F](REPORT-CA20F.md) and [CA22L](REPORT-CA22L.md) · Trace [`doc/trace/CA27B.md`](../trace/CA27B.md) · Base `d4b040b4` · Sources [`agda/clients/CA27B/`](../../agda/clients/CA27B), [`agda/test/refused/CA27B/`](../../agda/test/refused/CA27B), [`agda/ca27b/`](../../agda/ca27b)

## 1. Answer

**For a chain of independent `upTo` draws and one test, one path asks for every key of the sum.** It is the longest way: refuse every value but the last. This holds for every number of draws, every bound, every sum and every target, also one that can't be paid.

**So a search that ends has fuel for all these keys, and that is the price in CA20F's evidence.** Three things follow for such queries, for every solver budget and fuel:

- With the evidence of the sum's keys, the shorter list knows every search that ends.
- **An unknown status is then always "cut".** Nobody has to search a second time to learn it.
- If the sum has the keys of all draws, CA19F itself and the evidence of all draws are just as good.

The argument breaks for a draw that depends on another one, and for a draw that is read only behind the test. A draw that nothing uses breaks it for the evidence of all draws alone.

It is a study in the verified core. Nothing that landed is changed.

## 2. The argument

**One path pays for its keys.** A search spends one unit of fuel on each open key along a path. If one path asks for all open keys of a list, a search that ends had fuel for all of them (`Path.paid`). This is about any tree. It knows no solver, no hints and no numbers.

**One path through `upTo n` asks for all its keys.** Each choice offers a value or the rest. The value is a numeral and has no key. The path that always takes the rest comes to the end (`Numbers.upTo-along`).

**The sum joins these paths.** The generated subtraction reads every number of the sum to its end, even if too much is paid already. So the test doesn't stop the path, and it asks for the keys of all numbers of the sum (`Numbers.sum-asked`).

**Fresh names aren't needed.** The path takes the same side at every key. If two draws shared a key, it would still ask for it, and the evidence counts it once.

## 3. What is proved

| Statement | Name |
| --- | --- |
| A search that ends has paid for every listed open key that some path asks for | `Path.paid` |
| The same for the sum's keys and for all draws, after any earlier decisions | `Right.sum-paid`, `draws-paid` |
| **Such a search is known to end: shorter list with the sum's keys** | `Right.sum-knows` |
| **The same with all draws, and for CA19F, if the sum has all keys** | `Right.draws-know`, `CA19F-knows` |
| **An unknown status is "cut"** | `Right.unknown-is-cut` |
| Every chain of independent `upTo` draws meets the condition | `Chains.offer-through`, `offer-used` |
| `change`, for all arguments, budgets and fuels, for all three users | `Chains.change-known`, `change-unknown` |
| `wider`, with its unused draw, for the evidence of the sum's keys | `Chains.wider-known` |

The condition in `Right` is wider than `upTo`. Each number of the sum needs one way whose other sides have no open keys. It is computed from the number, and a user can give the way.

## 4. Earlier decisions

The evidence is also asked about a subtree, after some decisions.

- **A decision to go on** does no harm. The path starts further down, and both the fuel and the price are less (`Chains.after-decisions`).
- **A decision for a value** hides the keys behind it. They are still open, so the price counts them, and no path asks for them. In `Controls.stopped` a search with fuel for one key ends, and the price is 2.

For the verdict of a whole search this doesn't matter. By CA22L the test at the root says what it says at every skipped subtree.

## 5. Where it breaks

| Query | Keys | Most on one path | Who doesn't know that the search ends |
| --- | ---: | ---: | --- |
| `bundle 2 0 0`: `y` is up to `x` | 4 | 3 | everybody |
| `shown 1 1 2`: `w` is only in the pair behind the test | 3 | 2 | CA19F, and the evidence of all draws |
| `wider 4 1 2 1`: nothing uses `w` | 4 | 3 | the same |

**A dependent draw.** `y` has two keys if `x` is 2, and `x` is 2 after one choice. The way that asks for both keys of `x` ends with `x = 0`, and then `y` has none. The keys lie on different branches, and no evidence that counts keys can be exact. With `x` up to 1 one path still has all of them (`branching-less`).

**A guard before a draw.** The pair is read only after a payment. If no way pays, its keys are counted by all draws and asked for by nobody. The sum's keys aren't concerned.

## 6. Where translation and pruning restrict it

- **Translation.** The theorem is about CA19F's packages: draws, one test of a known target against a sum, then a pair of sums. A draw has to come out as `upTo` of a numeral. `Chains.Chain` asks for just that, and Agda checks it by computation for a closed or a parametrised query.
- **Translation again.** That a failed payment doesn't stop the path is a property of the generated subtraction. A subtraction that stops would lose keys behind it.
- **Pruning.** The bound is on the ordinary search. The pruned search may never walk the long path, and usually skips it. That is why the evidence is needed, and why the solver's budget doesn't occur in the bound.
- **No statement about "cut" for CA19F's own knowledge.** A cut can stay unknown. The theorem says only that unknown means cut.

## 7. What was checked

- **The compiled clients against an account in Python**, 13,840 requests: four verdicts, both prices and the settled outcome. All agree.

| Query | Arguments | The longest way has all draws' keys | The sum's keys |
| --- | ---: | ---: | ---: |
| `change` | 140 | 140 | 140 |
| `wider` | 198 | 66 | 198 |
| `bundle` | 72 | 36 | 36 |
| `shown` | 60 | 29 | 60 |

| Query | Requests where the search ends | Unknown to CA19F | Short list, all draws | Short list, the sum's |
| --- | ---: | ---: | ---: | ---: |
| `change` | 1,400 | 0 | 0 | 0 |
| `wider` | 2,970 | 774 | 762 | 0 |
| `bundle` | 990 | 216 | 216 | 216 |
| `shown` | 755 | 124 | 124 | 0 |

- **Two refused files.** `Dependent` claims that `bundle` is a chain. `BehindTest` claims that CA19F knows the end of `shown`.

## 8. What is new

CA26B (PR 1009, not used here) has a condition for closed arguments, where a user gives one way and Agda counts its keys. Here no count is made. The bound is proved from the shape of the numbers, for all arguments, and the condition is met by every chain.

## 9. Limits

- For a dependent draw nothing better than counting is offered. The exact price would be the largest number of keys on one path.
- The converse is older: with fuel for all draws' keys the search ends (CA22L). With the sum's keys alone that needs a pair that reads nothing else.
- No time was measured.

## 10. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca27b/roots.txt)`: exit 0.
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca27b/run.py check'`: about three minutes.
- `python3 agda/caf3/gate.py inventory --base d4b040b4e08da41f331411834f5893cb8300a5ec`: passed.
- `agda/scripts/check.sh` runs in CI and is what this step lands on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged.
