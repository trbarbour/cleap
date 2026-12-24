# Report: step CA11E (what one occurrence costs)

24 December 2026 · Claude for Timothy Barbour · Brief [CA11E](../TASK-AGDA-AFTER-474.md#ca11e) · Review [§2](../REVIEW-AGDA-THROUGH-474.md#2-fuel-multiplicity-and-a-boundary-case) · Trace [`doc/trace/CA11E.md`](../trace/CA11E.md) · Base `fed85041` · Sources [`agda/clients/CA11E/`](../../agda/clients/CA11E), [`agda/test/refused/CA11E/`](../../agda/test/refused/CA11E), [`agda/ca11e/`](../../agda/ca11e)

## 1. Answer

**The search with fuel `f` returns exactly the derivations whose price is at most `f`.** The price of a derivation is the number of choices on its path that were still open when the path met them. This is proved for every finite tree, every value and any decisions made before the search, whether the search is cut or not.

**For the full triangle the review's count is now a theorem, for every number and fuel.** At fuel `f ≤ n` there are f(f−1)/2 pairs, and one more at `f = n`. Above `n` there are all (n+1)(n+2)/2. No lemma was left open. So for 128 there are 2,016 pairs at fuel 64, 8,129 at 128 and 8,385 at 129.

**Prices say nothing about when a search is finished.** A tree can have returned every success and still be cut, because what remains fails. The fuel for the whole tree is `need` of CA10E, and stays a separate number.

Everything is proved in the compatible core. No shared module was changed. Nothing here says how long a search takes.

## 2. The price theorem

`price δ t d` in `Price` follows the derivation `d`. A choice that is already decided adds nothing. An open one adds 1. Neither fuel nor the search occurs in it.

| Statement | Name |
| --- | --- |
| The derivation behind a returned position costs at most `f` | `paid`, `returned→paid` |
| A derivation that costs at most `f` has a position at `f`, which reads back as that derivation | `bought` |
| It has only one | `one-position` |
| So positions at `f` correspond to derivations with price ≤ `f`. The map is the reader, and this holds after a cut too | `admitted` |
| The price is the least fuel that returns the derivation, so no other number has these properties | `price-determined` |
| No derivation costs more than `need` | `price≤need` |

CA8's `exact` gave the correspondence only for exhausted results. `admitted` gives it at every fuel.

**The order of the search doesn't matter.** The two laws form the record `Priced`, for any of CA10E's providers. CA10B's right-first search satisfies it with the same `price`, by its own recursion (`searchedᴿ-priced`). Two providers with one price return the same occurrences at every fuel (`same-occurrences`), and the two readers agree on them. For these two searches CA10B's `mirror` had shown this already, from their code. Here it follows from the price alone, so it also covers a third search that proves `Priced`.

**In the source.** `Source.Through` carries this over to source derivations through one translation, the same at every fuel. Its reader is CA8's `source`, by `refl`. A source derivation is behind a position at fuel `f` exactly when its price is at most `f` (`found→paid`, `paid→found`).

## 3. The full triangle

The price of the pair (x, y), for y ≤ x ≤ n, is `priced-at`:

| Pair | Price |
| --- | --- |
| (0, 0) | n |
| (x, 0) with x > 0 | n + 1 |
| (x, y) with y > 0 | n − y + 2, whatever x is |

`triangle-price` proves it for every derivation of the generated tree, and `triangle-source-price` for the source. Each pair has one derivation (`only-derivation`). `triangle-returns` says which pairs a fuel returns without mentioning a search: those with y ≤ x ≤ n and `priced-at n x y ≤ f`.

**The counts** are `triangle-count` for `f ≤ n` and `triangle-count-all` above. `twice-lower` says that `lower` is the formula f(f−1)/2.

**The boundary.** The pair (0, 0) is the one that costs `n`. The last choice for the first field decides both 1 and 0, and 0 then needs no second draw. This is the `[f = n]` in the count. At `n = 0` there is no choice at all, so fuel 0 returns (0, 0), exhausted.

**The whole tree** needs `n + 1`, and 0 when `n` is 0 (`triangle-need`). Here this is also the greatest price, since no branch of this tree fails.

## 4. The four controls

| Case | What it shows | Name |
| --- | --- | --- |
| A key met again, or decided before the search | The path has two choices and the price is 1, or 0 if the key was decided at the start. Counting every choice on the path gives a wrong price | `again`, `depth-is-too-much` |
| Equal values, unequal prices | The two 7s of one tree cost 1 and 2. At fuel 1 the value 7 is there and the second occurrence isn't. No function of the value is the price | `sevens`, `far-is-missing`, `no-price-of-values` |
| A failing tree without successes | It has no derivation, so no price, and still needs one unit to be exhausted | `barren` |
| A cut with every success present | Every price is at most 1. At 1 the result is `[7]`, cut, and at 2 it is `[7]`, exhausted | `residue`, `all-there`, `prices-dont-finish` |

Five refused files each have an accepted twin before the refused line: `PathLength`, `OtherOccurrence`, `OtherStart`, `AllPaidIsNotFinished`, `BoundaryPair`.

## 5. What could guide a scheduler

This section is an argument from the definitions, apart from the theorems that it names. No scheduler was written.

**Usable without enumerating the tree: the price so far.** On the way down, a scheduler knows how many open choices it has passed. The price of any derivation below is this number plus what is still to come. So the number is a lower bound for everything below, and costs one addition for each open choice. It supports two things:

- **Dropping a branch.** Once the number exceeds the budget, nothing below can be returned at that budget.
- **Cheapest first.** Taking pending nodes in the order of this number gives the occurrences in order of price.

Since `same-occurrences` holds whatever the order, a scheduler that proves `Priced` returns at each fuel the same occurrences as the present one.

**Not usable: the price of an answer before it is found.** It belongs to a derivation and not to a value (`no-price-of-values`). In general one has it only on arriving. A program can have a closed form, as the triangle has, but each needs its own proof.

**Not usable: prices as a sign of completion.** The price so far doesn't tell whether a node leads to any success. A scheduler that stops when all known successes are paid for can't report `exhausted`. That needs `need`, or an empty frontier.

## 6. Comparison with an independent account

`agda/ca11e/prices.py` has its own definition of the price: the number of different keys on a whole path that weren't decided at the start. Agda has to compute the same by `refl`.

| Compared | Extent |
| --- | --- |
| Prices of all derivations, `need`, and both searches at every fuel up to `need + 1`, in order and with status | 60 random trees from a fixed seed, and the generated triangle for n from 0 to 10: 816 equations |
| `priced-at`, the count and `tree-need` | n from 0 to 10: 363 equations |
| The count's formula, the draws and CA10F's enumerator, in Python alone | n from 0 to 60, fuel 0 to n + 2: 2,013 cases |

The script refuses to pass if the random trees lack one of the shapes in section 4. Of the 60, 48 have a key met again or decided before, 20 have equal values at unequal prices, 1 fails throughout, and 2 have every success before the end.

It also tries three wrong accounts, and Agda must refuse some of their equations: a key met again is paid twice, (0, 0) is priced like the other pairs with 0, and a search counts as exhausted once every success is there. All three were noticed.

## 7. Trust and limits

Each module was checked as a root from no interface files, in a copy without the Cubical library. `agda/caf2/run.sh roots` gave its verdict, compatible core, for all four together.

| Root | Our modules reached | Builtin modules |
| --- | --- | --- |
| `Price` | 8 | 8 |
| `Controls` | 9 | 8 |
| `Source` | 33 | 14 |
| `Triangle` | 45 | 14 |

Every one of our modules reached has exactly the options `--safe --cubical-compatible`, under a library file with `--safe -W error`. There is no postulate and no new assumption. What is trusted is Agda's checker with these builtins. `Source` and `Triangle` also rest on the generator's written association of a declaration with its source term, as CA10F does, and reach the reflection builtins through it.

**Audit classes** ([Architecture §6](../ARCHITECTURE.md#agda-audit-classes-and-strictness)). All four roots are verified core. None reaches `Agda.Builtin.Strict` or either `Program` module. The step has no executable support, and no driver with input and output. `prices.py` writes two modules of equations into its temporary copy, `Compared` and `Formula`. They are tests outside both classes, and nothing imports them.

- **Finite trees only**, and fuel that counts open choices on a path. Another policy needs another price.
- **The price isn't a measure of time.** Choices that are already decided, failing branches and the evaluation of the program are free in it.
- **Nothing was compiled**, and no timing was taken, as the brief says.
- **The count is of occurrences.** For the triangle this is the count of pairs, since each has one derivation.
- **The samples are small.** They test the definitions. The general statements rest on the proofs.

## 8. Reproducing this

- The replay: `nix-shell agda/toolchain.nix --run 'python3 agda/ca11e/prices.py'`, about two and a half minutes, nearly all of it for CA8's and CA10F's modules from clean. With `compare` it takes under a minute. It uses the machine's Python 3.12 or later. CI doesn't run it.
- The audit of the roots: `agda/caf2/run.sh roots clients/CA11E/Price.agda clients/CA11E/Controls.agda clients/CA11E/Source.agda clients/CA11E/Triangle.agda`.
- The whole pilot check: `agda/scripts/check.sh`. All its parts passed on these modules over `c524fd6a`, whose Agda sources are those of the base. The base only divides that check into more parts, and CI runs it in that form.
- Versions: Agda 2.8.0.2 from `agda/toolchain.nix`, which is unchanged. The tested revision and its CI run are named in the pull request.

## 9. Recommendation

1. **State what a search returns at a cut by `Priced`.** It says more than soundness and lets a client compare two schedulers at one budget.
2. **Give a cheapest-first or resumable search the price so far**, and let it prove `Priced`. Keep completion with `need` or the frontier.
3. **Correct the general use of CA10F's enumerator.** It derives the status from the greatest price, which is right for its own family and wrong in general, as the review says. `prices.py` shows the general rule.
4. **Move into shared code only on a second use.** `price`, `paid` and `bought` are the candidates.

No decision of Tim's is needed for this step to land.
