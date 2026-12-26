# CAF10: how much the audit depends on the order of imports

26 December 2026 · Base `ebae456` · Brief: CAF10 in `doc/TASK-AGDA-CA23.md` ([PR 813](https://github.com/trbarbour/cleap/pull/813)) · [Trace](../trace/CAF10.md)

> **Afterwards, 26 December:** Tim approved P1, and the audit has the check of tokens ([trace](../trace/CAF10.md#the-check-of-tokens-in-the-audit-26-december-a-change-of-its-own)). Building it showed a mistake in this study's list: the number in `infixl 6 _and_` and the text in a `WARNING_ON_USAGE` pragma need no builtin, but the study's check counted them. It would have refused a correct module that has a fixity and doesn't import the type of numbers. The study has no such module, so the results below stand. Only the count of 427 modules in section 4 includes such literals; without them it is 384. The gap with a `let` in a `do` (section 7) is closed: Agda's grammar allows a `do` in the expressions of a `with` only within brackets, so the check matches the brackets. `trial.py` now uses the audit's rules, and the evidence in `kinds.txt` shows its findings, with seven new controls.

## 1. Results

The audit checks all roots in one run of Agda, through a module that imports them. While Agda checks a module, it has the builtins of everything imported *before* it, even by unrelated modules ([CAF9B](REPORT-CAF9B.md), section 4). So a module can use a builtin that it doesn't import, and whether it passes depends on the order. I call that borrowing.

1. **Today's study doesn't depend on the order.** I checked each of its 694 modules again with nothing loaded but what it imports. All 694 passed and gave the same interface as in the run together, byte for byte.
2. **The dependence is simple.** An order fails exactly if a borrower comes before every module that brings the builtin. A small model of that agrees with Agda on all 216 orders of five sets of roots.
3. **It arises when Agda elaborates the module, not in the collector.** The same source is accepted or refused. The collector reports truthfully what the interface says, but it can't know that an import is missing.
4. **A borrower in a private, unused definition is invisible to a check of names.** Agda drops the definition from the interface. That is the limit of the rule in [PR 807](https://github.com/trbarbour/cleap/pull/807).
5. **The interface still shows it.** Agda keeps the kind of every token of the source, so a number in a dropped definition is on record. A check of tokens found every borrower that I made, public or private. For the whole study it needs one reading of the interfaces, 19 seconds.
6. **Checking every root by itself is no option.** It would take about 39 times the audit's time.

I recommend adding the check of tokens to the gate, beside the rule on names ([section 6](#6-what-i-recommend)). It changes what the audit guarantees, so it is Tim's decision. It isn't urgent: nothing borrows today.

## 2. The small cases

`trial.py kinds` takes seven ways to use a builtin without naming it. Each stands in a public definition, in a private one that nothing uses, and in one without a name (`_ = …`). The landed collector runs on two roots, the borrower and a module that imports the builtin, in both orders. The twin imports the builtin itself ([`kinds.txt`](../../agda/caf10/recorded/kinds.txt)).

| | Helper first | Helper last | Names | Tokens | By itself |
| --- | --- | --- | --- | --- | --- |
| Borrower, public | Passes | Refused | Seen | Seen | Refused |
| Borrower, private or without a name | Passes | Refused | **Not seen** | Seen | Refused |
| Twin with the import | Passes | Passes | Nothing | Nothing | Passes |

All seven ways behave alike, in 40 cases: a number, a decimal number, a character, a text, `quote`, `quoteTerm`, and `with x in e`. The last one uses the builtin equality.

In each passing order the collector's evidence says only that the borrower imports `Agda.Primitive`.

## 3. All orders of small sets

`trial.py orders` ([`orders.txt`](../../agda/caf10/recorded/orders.txt)):

| Roots | Orders that pass |
| --- | --- |
| One that binds, a borrower, a private borrower, one with its own import, one without a number | 60 of 120 |
| A shared borrower, and one of its users imports the builtin before it | 8 of 24 |
| The same, but that user imports the builtin after it | 8 of 24 |
| No borrower | 24 of 24 |
| One module brings the builtins of all 22 modules of Agda's own that safe, Cubical-compatible code can import, and the others borrow nothing | 24 of 24 |

- **The model is right in all 216.** It follows Agda's order: a module is checked when it is first needed, after its imports.
- **Among the orders that pass, nothing differs:** neither the evidence nor any interface.
- **The order of the import lines inside a module counts too.** In the third set the helpful user can't be checked by itself, though it imports the builtin.

The last set looks for a quieter effect: a module that passes either way, but is elaborated differently because more builtins are there. I found none. In Agda's source, a missing builtin mostly leads to a refusal. The few places that go on without it concern types that a module can only have through its imports, or builtins that Agda always loads. That is my reading of version 2.8.0.2, and no proof.

## 4. The present study

`trial.py whole` ([`whole.txt`](../../agda/caf10/recorded/whole.txt)), on all 640 roots:

- **Together:** 694 modules in 777 seconds.
- **By names and by tokens:** no borrower. 427 modules write a token that asks for a builtin, and each reaches the builtin by its imports.
- **Each module by itself:** Agda gets a tree with the interfaces of all other modules and loads only those that the module imports. A run counts only if Agda says that it checked this module and nothing else. All 694 interfaces are the same as before.

By induction along the imports, every order of these roots gives these interfaces, if nothing but earlier imports makes a difference. For this one commit that is stronger than trying orders.

## 5. What isolation costs

`trial.py sample` checked twelve roots from nothing, one after another on an idle machine. They are spread evenly over the roots, in the order of the work that each needs ([`sample.txt`](../../agda/caf10/recorded/sample.txt)).

| | Time | Modules checked |
| --- | --- | --- |
| Twelve roots, one by one | 636 s | 369 |
| The same modules once each, in the run together | 283 s | 181 |
| All roots together | 777 s | 694 |
| All 640 roots one by one, **estimated** | about 30,200 s | 19,362 |
| Each module by itself over ready interfaces | 1,752 s, or 442 s on four cores | 694 |

All twelve gave the same interfaces as the run together. The estimate adds up the times from the run together. For the twelve sampled roots that sum is right to within 7% for each root that takes over 20 seconds.

The last row needs the run together first, so it comes on top of the audit. These are single runs on one machine, so take them as sizes and not as precise figures.

## 6. What I recommend

**P1. Add the check of tokens to the gate, once PR 807 is in.** The rule: if a module writes a number, a text, a character, `quote`, `quoteTerm` or `with … in`, then its imports must reach a module that binds the builtin. The gate's reader opens each interface already, so it is a few lines there and one rule in the collector, with next to no extra time.

What the checks cover:

| | Sees | Misses |
| --- | --- | --- |
| Names (PR 807) | Any builtin that a kept definition mentions, however it came there | Definitions that Agda dropped |
| Tokens (P1) | Every definition in the source, for the seven ways above | A way that isn't on the list |
| Both | | A way not on the list, in a dropped definition |
| Each module by itself | Everything | Nothing that depends on earlier imports |

**P2. Run `trial.py whole` when the pin changes,** and not in CI. It would show a way that the list doesn't have, if the study uses it. It takes about 20 minutes.

**What not to do:** shuffle the roots in CI. An order can hide a borrower, and half of the 120 orders above do.

## 7. Limits

- Borrowing proves nothing false. The builtin is Agda's own, and Agda checks the module. What suffers is the evidence about imports.
- The list of seven ways comes from reading Agda's source for uses of a builtin that no name in the program leads to. A new pin needs a new look.
- *(Closed, see the note at the top.)* A `let` without `in` inside a `do` can hide the `in` of a `with` around it from the check of tokens.
- The check of tokens relies on Agda's record of them, which its own highlighting uses. It doesn't read the sources itself.

## 8. Replay

```sh
python3 agda/caf10/trial.py kinds                 # a quarter of a minute
python3 agda/caf10/trial.py orders                # a third of a minute
python3 agda/caf10/trial.py whole DIRECTORY       # 20 minutes on four cores
python3 agda/caf10/trial.py sample DIRECTORY 12   # 11 minutes, after `whole`
```
