# Report: step CA18D (drawing bits under repeated and already decided keys)

25 December 2026 · Claude for Timothy Barbour · Brief [CA18D](../TASK-AGDA-CA18.md#ca18d) · Trace [`doc/trace/CA18D.md`](../trace/CA18D.md) · Baseline `e246aad5` · Sources [`agda/clients/CA18D/`](../../agda/clients/CA18D), [`agda/test/refused/CA18D/`](../../agda/test/refused/CA18D), [`agda/ca18d/`](../../agda/ca18d)

The brief and the review came to `main` after the baseline, so their links work once this step is merged.

## 1. Answer

**CA14C's result holds for any keys and any earlier decisions, with two changes.** A row must be consistent, and a draw costs fuel only if its key is new and open. A row is **consistent** if every position with a decided key has the decided bit, and positions with the same key have the same bit. All of this is proved in the verified core, for every number of positions and every conjunction of guards:

- **Paths.** The successful paths correspond one to one to the consistent rows that satisfy the guards. Both maps are given, and they are inverse to each other.
- **Fuel.** Let k be the number of different keys that are open at the start. With fuel k or more the search is exhausted. With less it returns nothing and is cut, even if the guards contradict each other.
- **Order.** The answers come in ordinary lexicographic order of the positions, `false` first.

**The conversion to lexicographic order changes nothing.** The search decides keys in the order in which they first occur. Listing the rows by key in that order, and spreading each bit over its positions, gives the same list as filtering all rows of positions (`by-key`). Another order of the keys does not (`by-name-falls`).

## 2. The statement

The programs are those of [CA14C](REPORT-CA14C.md), imported and unchanged: `n` draws, then a conjunction of equalities and disequalities between positions and constants, then a result made from the row. The search is `Kics.Runtime.search`. A row has one bit for each **position**, so a key that occurs twice has its bit in the row twice.

`Consistent n δ ks ρ` is a pair of demands. `Presets` compares each position with the earlier decisions `δ`. `Aliases` compares positions with each other. Neither one changes `δ` or follows the search.

`open-keys` lists the different open keys as they first occur, and `need` is its length. `consistent-models` starts from CA14C's `models` and drops the inconsistent rows.

For all `n`, `δ`, `ks`, `gs`, `g` and `f`, with no hypothesis on the keys:

```
need n δ ks ≤ f      →  search f δ (program n ks gs g) ≡ outcome (map g (consistent-models n δ ks gs)) exhausted
suc f ≤ need n δ ks  →  search f δ (program n ks gs g) ≡ outcome [] cut
```

## 3. What is proved

| Statement | Name |
| --- | --- |
| **One path for each consistent row that satisfies the guards, and no other** | `Paths.row-path`, `paths≅rows` |
| The same for any result made from the row | `result-rows` |
| CA14C's condition along the search is the same as the two demands | `fits≅consistent` |
| **The result with enough fuel: order, repetitions, status** | `Order.ordered` |
| **The result with too little fuel** | `short` |
| Both, for every fuel | `at-every-fuel` |
| Each consistent model is in the list once, and its position is its path | `listed`, `positions` |
| The order of the draws gives the filtered list of all rows | `walk-fitting` |
| **Listing by first occurrence of the key gives the same list** | `Keyed.by-key` |
| Each answer is before all later ones, with "before" defined apart from the lists | `answers-rise` |
| `open-keys` has each open key of the word, once, and no other key | `Word.listed-open`, `open-listed`, `listed-once` |
| The cost is never more than the number of positions | `Keyed.need-bound` |
| **For distinct open keys the cost is `n` and every row is consistent**, so CA14C's result is a special case | `distinct-need`, `distinct-models` |

One half was there already. CA14C proves `all-paths` for any keys, with a condition `Fits` that changes the decisions as it goes along the word. What is new is the condition that doesn't, the cost, the order and the status.

## 4. Controls

| Case | What happens | Name |
| --- | --- | --- |
| Empty word | One row at fuel 0 | `empty-word` |
| All keys decided | One row at fuel 0. If a key was decided twice, the latest decision counts | `all-preset`, `later-wins` |
| A guard against a decision | The guards have two models, and none is consistent. The search is exhausted with no answer | `against-decision` |
| A guard against a repetition | `x ≠ y` on one key: no answer, exhausted at fuel 1 and cut at fuel 0 | `against-repetition` |
| The words `a b a` and `b a b` | The keys first occur in opposite orders. The rows of positions are the same list | `first-seen`, `both-words` |
| `b a b`, listed with `a` first | Another order, which isn't lexicographic | `by-name-lists`, `by-name-falls` |
| One unit short | `b a b` needs 2. Fuel 1 is cut. If `a` is decided, fuel 1 is enough | `one-short`, `one-decided` |
| Cost = length of the word | Refuted by `a a` at fuel 1 | `not-by-length` |
| Repetitions forgotten | Refuted by `a a`: four rows are predicted and two are found | `not-without-alias` |

If the repeated key is already decided, forgetting the repetition does no harm, since the decision fixes both positions (`alias-from-decision`). So a test of that mistake needs an **open** repeated key.

Six refused files each have an accepted twin before the refused line: `LengthAsCost`, `ForgottenAlias`, `ForgottenPreset`, `OrderByName`, `OneUnitShort`, `InconsistentRow`.

## 5. The finite experiment, repeated

`agda/ca18d/draws.py` runs every case that the [review](../REVIEW-AGDA-THROUGH-621.md#a-check-on-extending-the-draw-theorem) describes. The difference is what is compared. The review compared two models. Here Agda computes `Kics.Runtime.search` itself, and its rows, order and status must equal the script's list by `refl`. The script's account has no tree and no search: it filters the rows of a truth table.

| | Review | Here |
| --- | --- | --- |
| Cases | 13,662 | 13,662 |
| With a repeated key | 12,960 | 12,960 |
| Cut | 2,736 | 2,736 |
| Cut, and without any row | 624 | 624 |
| Disagreements | 0 | 0 |

The script also draws 40 larger programs from a fixed seed, with up to five positions, three keys, three guards and three earlier decisions. There it compares `need`, `fitting` and the list by key too.

**Wrong accounts.** Six were refused: the length as the cost, repeated keys that may differ, a decided key that costs a unit, a forgotten decision, the oldest decision instead of the latest, and rows listed by the name of the key.

**Wrong definitions.** On a copy, four changes to `Word.agda` were each refused by a proof and not only by an example: the length as the cost, a drawn key that costs again, forgotten repetitions, and forgotten decisions.

## 6. Trust and limits

All five modules are **verified core** ([Architecture](../ARCHITECTURE.md#agda-audit-classes-and-strictness)). There is no executable support. Each was checked as a root from no interface files, in a copy without the Cubical library, with exactly the options `--safe --cubical-compatible` and warnings as errors. There is no postulate and no new assumption. They import `Kics` and CA14C only, and nothing of CA15A or any solver.

- **Proofs:** section 3. **Finite checks:** sections 4 and 5. **Measurements:** none.
- **All draws come before the guards.** A guard between two draws can end a branch early and then needs less fuel, as CA14C's `early-status` shows. `short` would be false there.
- **The keys are fixed.** A key that depends on an earlier bit isn't covered.
- **Two values for each key.**
- **`consistent-models` takes 2ⁿ steps.** It is a specification. The list by key has 2ᵏ rows.
- **No link to generated programs.** That a compiled source program has this form isn't shown here.

## 7. Reproducing this

- The replay: `nix-shell agda/toolchain.nix --run 'python3 agda/ca18d/draws.py'`, about a minute. CI doesn't run it.
- The audit of the roots: `agda/caf2/run.sh roots` with `clients/CA18D/` and each of `Word.agda`, `Paths.agda`, `Order.agda`, `Keyed.agda`, `Controls.agda`.
- The whole check: `CLEAP_AGDA_BASE=e246aad5c507151036597e348246ab60e8d795b5 agda/scripts/check.sh`. All eight parts and the audit of the roots passed on this baseline.
- The smallest witnesses: the word `a a` for the cost and the repetition, and `b a b` for the order.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged.

## 8. Recommendation

1. **State results by position and costs by key.** A client can keep its row as it is. Only the fuel has to look at the keys.
2. **A solver that stands in for this search needs the word and the earlier decisions**, and not only the guards. CA14C's `Solver` gets the number of bits and the guards. The missing part can be given to it as equalities between positions and constants, since that is all that consistency says. This step doesn't prove that translation.
3. **Compute the status from `need`.** Whether the solver found a model says nothing about it: 624 cases of the experiment are cut and have no row.

No decision of Tim's is needed for this step to land.
