# Report: step CA14F (a payment by its rank, with its occurrence)

25 December 2026 · Claude for Timothy Barbour · Brief [CA14F](../TASK-AGDA-AFTER-528.md#ca14f) · Continues [CA12D](REPORT-CA12D.md) and [CA11H](REPORT-CA11H.md) · Trace [`doc/trace/CA14F.md`](../trace/CA14F.md) · Base `f0a3889123` · Sources [`agda/clients/CA14F/`](../../agda/clients/CA14F), [`agda/test/refused/CA14F/`](../../agda/test/refused/CA14F), [`agda/ca14f/`](../../agda/ca14f)

## 1. Answer

**Yes. A client can ask for the payment at a rank and gets the payment, its exact charge and the occurrence it belongs to, without listing anything.** The payments are the solutions of x + 2y = t with x ≤ b and y ≤ c. The rank counts them from 0 by increasing y, before any budget. `select` gives one of three results, each with its own proof:

| Result | Evidence | What a larger budget does |
| --- | --- | --- |
| `beyond` | The number of solutions is at most the rank | Nothing: there is none at any fuel (`no-rank`) |
| `dear` | The rank is in range, and its charge is above t + fuel | The payment is returned from the fuel charge − t on (`survives`, `survived`) |
| `chosen` | The rank is in range, and its charge is at most t + fuel | It stays |

**The rank is also the place after the budget, and that needs a theorem.** For any filter, an entry's new place is the number of kept entries before it (`after-filter`), and that can be smaller (`moved`). For these charges it is the same number (`rank-kept`), because a greater y never costs less. So `lookup` says that the selection is exactly what stands at that rank in CA12D's reference at the given fuel.

**It holds for a generated program too.** `generated` proves that CA11H's certified query `change` returns the reference's outcome at every fuel. Each rank is then one derivation of its tree, whose price is the charge (`rank-price`). The search returns that derivation under that rank exactly at the fuels that pay for it (`rank-returned`, `rank-refused`).

CA13D has landed and proves a link of its own to `change`. Nothing of CA13D or CA14D is imported, copied or appealed to here.

## 2. The rank and its payment

With CA12D's bounds, the solutions have y from `lowest t b` to `highest t c`. So the rank r is in range if r < highest + 1 − lowest, and then

> y = lowest + r, x = t − 2y, and charge = b + c + y + [x > 0] + [y > 0],

where [ ] is 1 if the condition holds and otherwise 0. The charge is CA12D's: the fuel that the two draws spend, with t added so that nothing is subtracted. Each part is a fixed expression in +, −, a halving and comparisons, by the machine's operations. I give no bound as a theorem, and the brief asks for none.

`at-rank` proves that this is the entry with that number in the solver's interval, and `unfiltered` that it has the same number in the reference at every fuel from b + c on, where nothing is filtered away.

## 3. The occurrence

The reference returns payments only, so an occurrence needs a name. `labelled` is the same two draws, and each answer carries its decisions, the first one first: `false` takes the number in hand, and `true` goes on below it.

- **The labels only name what is there.** Without them it is CA12D's reference, in list, order and status, at every fuel (`unlabelled`).
- **The label at a rank is calculated** from the two numbers (`occurrence`), and `lookup` finds it in the search.
- **Its length is the cost:** length + t = charge (`spent`).
- **An occurrence has one place.** Wherever the reference returns it, it stands under its rank (`only-place`).

Writing a label out takes as many steps as it has decisions, at most b + c. The payment and the charge don't need it.

## 4. What a client that shows less keeps

| View of each answer | Order and place | Which payment it was |
| --- | --- | --- |
| Constant, with the label | Kept, at every budget (`shown-at`) | The label gives it back (`recovered`), and different ranks have different labels (`labels-differ`) |
| Constant, without the label | Only the number of answers is left (`only-the-number`) | Lost: no function of what stands at a rank gives back two different payments (`no-telling`) |

A client that is given only a place in a bare list still knows the rank, and can calculate the payment again from t, b, c and the rank. The bare list doesn't show it.

## 5. Controls

The first example is t = 6, b = 4, c = 3. Its payments (4, 1), (2, 2) and (0, 3) cost 4, 5 and 5 units of fuel.

| Case | Result | Shown by |
| --- | --- | --- |
| Fuel 4, ranks 0 to 3 | chosen; one unit short; one unit short; no such rank | `at-4` |
| Fuel 5, the tie | ranks 1 and 2 are both chosen, with different labels | `at-5`, `tie` |
| Fuel 5 and 6: the list is complete and the search is cut | The selection doesn't say whether the search has ended | `complete-and-cut`, `says-nothing-of-the-end` |
| t = 120, b = 120, c = 60: both ends, one unit below, one rank past | chosen, short by 1, no such rank | `ends` |
| t = 0 | (0, 0) at rank 0, for b + c | `nothing-to-pay` |
| One bound 0 | one rank | `zero-bounds` |
| Impossible: 241 from 120 ones and 60 twos; 5 from twos | no rank at any fuel | `impossible`, `never` |
| A filter that drops the second of three entries | the third moves to the second place | `moved`, `no-general-law` |

The six refused files each have an accepted twin before the refused line: a payment above the budget told as absent (`DearIsNotAbsent`), ranks from 1 (`RankFromZero`), a complete list taken for a finished search (`CompleteIsNotEnded`), a tie taken for a rise (`TieIsNotDearer`), one label for two occurrences (`SameLabel`), and an old place used after a filter (`PlaceMoves`).

## 6. The compiled comparison

`agda/ca14f/run.py` spends the fuel unit by unit over both draws and writes down each decision. It knows no interval, and no formula for a charge or a label. The outputs are in [`recorded.txt`](../../agda/ca14f/recorded.txt).

For 2,773 queries the labelled reference and the generated program agree with it, in payment, order and status, and the reference in its labels too. The grid is b and c up to 5, every t up to b + 2c + 1 and every fuel up to b + c + 1, with some queries for bounds 40 and 20. At 9,888 ranks the selection agrees: 2,038 chosen, 2,304 above the budget and 5,546 out of range. In 460 queries the list is complete and the search is cut. Four faulty accounts are each noticed: ranks from 1, above budget told as absent, ranks from the other end, and a zero that isn't free.

**No time was measured,** and nothing is claimed about speed.

## 7. Trust and limits

| Module | Class |
| --- | --- |
| `Rank`, `Lists`, `Occurrences`, `Ranked`, `Projected`, `Controls` | Verified core, about the reference |
| `Generated` | Verified core, about CA11H's generated `change` |
| `Program` | Executable support, without `Agda.Builtin.Strict` |
| `ca14f/Main` | Outside both, since it does input and output |

- **Machine-checked:** sections 1 to 5. **Observed at run time:** section 6.
- **Trusted:** Agda's checker, and for section 6 also its backend and GHC.
- **The place under a budget holds for these charges.** With another coin or another order of draws the rank before the filter is still right, and the place after it has to be counted or proved again.
- **The labels of section 3 are the reference's.** For the generated program the occurrence is a derivation. That both follow the same decisions one by one isn't stated. What is proved is the same payment, rank and price.
- **Nothing is said about the status.** A client that needs it compares b + c with the fuel.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca14f/run.py check'`, under two minutes, most of it compiling. CI doesn't run it.
- `agda/caf2/run.sh roots $(grep -v '^#' agda/ca14f/roots.txt)`
- `agda/scripts/check.sh`, the whole pilot check. It finds the new group and its six refused files by itself.
- The smallest witness: `at-4` and `at-5` in `agda/clients/CA14F/Controls.agda`.
- Versions: Agda 2.8.0.2 from `agda/toolchain.nix`, which is unchanged.

## 9. Recommendation

**Accept selection by rank for CA11H's payment query.** A client that wants one payment, or a page of them, can ask by rank and needn't list the others. Keep the two reasons for no payment apart, since only one of them can change with the budget. A client that shows less than the payment should keep the label if it may have to come back to an occurrence.

No decision of Tim's is needed for this step to land.
