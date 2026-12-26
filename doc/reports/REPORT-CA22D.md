# Report: step CA22D (which halted assignments one waiting item stands for)

26 December 2026 · Claude for Timothy Barbour · Brief [`doc/TASK-AGDA-CA22.md`](https://github.com/trbarbour/cleap/blob/main/doc/TASK-AGDA-CA22.md), CA22D · Trace [`doc/trace/CA22D.md`](../trace/CA22D.md) · Base `cf83846` · Sources [`agda/clients/CA22D/`](../../agda/clients/CA22D), [`agda/test/refused/CA22D/`](../../agda/test/refused/CA22D)

## 1. Answer

**A waiting item of CA20D's account stands for all assignments that agree with the decisions it keeps.** This is also true for a block that is paid in part. The search has drawn some of its keys there, but every way through these draws halts, so none of their bits is lost.

**These sets are a partition of the halted assignments** (`partition`, `apart`). An assignment to a covering word of keys halts in the search exactly if it is in the set of a waiting item, and then it is in one only.

**So the halted assignments can be counted from the items alone.** An item weighs 2^k, where k is the number of keys of the word that its decisions leave open. The sum is the number of rows in the flat table that halt (`weights`). The walk looks at each item once, and lists nothing below it.

**One item can stand for many halted ends of the search:** 2^p, if p units of its block are paid (`how-many-ends`). Item by item they are CA20C's halted ends, in the same order (`grouped`).

All of it is in the verified core. Nothing was compiled or timed.

## 2. The parts

| Module | Content |
| --- | --- |
| `Stands` | What runs: `weigh`, `halting`. And `stands-for`, the halted ends of an item, for the proofs |
| `Priced` | Trees with one price: either no path halts, or all do |
| `Grouped` | The halted ends, item by item |
| `Sets` | The set of an item, and the partition |
| `Weight` | The sum against the flat table, and the number of visits |
| `Controls` | Closed cases, and wrong ways |

**Routes had to be translated.** An item's position has a step for every split of the plan. The route of an end has steps on open keys only. `drop-preset` leaves out the steps whose key was decided before, along the way or before the run.

Landed definitions used: CA20D's `account` and `waiting`, CA20C's `ends`, `fate`, `Covers` and `place`, CA19B's `follow`, `power` and `how-many`, CA18D's `need`.

CA21H is about any tree. It landed after this step was written, so it isn't imported here. `Priced` repeats one of its definitions, `Price`.

## 3. What is proved

For every plan, every fuel and all decisions before the run:

| Statement | Name |
| --- | --- |
| **The halted ends are those of the first item, then those of the second, and so on** | `grouped` |
| An item has 2^p of them, for p paid units | `how-many-ends` |
| Its decisions are those of its position without the preset steps | `whole` |
| All paths through a block have one price, whatever its guards are | `block-price`, `fate-priced` |

For a word of keys that covers the plan (CA20C's `Covers`):

| Statement | Name |
| --- | --- |
| **An assignment halts exactly if it is in the set of a waiting item** | `partition` |
| No assignment is in two sets | `apart` |
| The set of an item is divided among the halted ends that it stands for | `its-ends` |
| **The sum of the weights is the number of rows that halt in the flat table** | `weights` |

About the walk:

| Statement | Name |
| --- | --- |
| It looks at each item once | `each-once-looked` |
| On CA20D's family of nested splits it looks at 2^f items, for f units and any greater depth | `visits-nested` |

The partition is a one-to-one correspondence between proofs, not only an equivalence.

## 4. Controls

| Case | Items | Halted ends | Weight | Name |
| --- | ---: | ---: | ---: | --- |
| A block of three keys, two of them paid | 1 | 4 | 8 | `inside-ends`, `inside-weight` |
| A block of two keys, one paid | 1 | 2 | 4 | `smallest` |
| One key split twice, then an open split | 1 | 1 | 2 | `again-dropped` |
| The same, with the key decided before the run | 1 | 1 | 2 | `before-run` |
| A block with a guard that no row satisfies, one of two keys paid | 1 | 2 | 4 | `hopeless-weighs` |
| Three nested splits, one unit | 2 | 2 | 8 | `depth` |
| The same draws as one block | 1 | 2 | 8 | `depth` |

In the last two rows CA19B's flat list has 8 branches for the splits.

| Wrong way | It gives | Right | Shown by |
| --- | ---: | ---: | --- |
| One halted end for each item | 1 | 2 | `not-one-each`, `ItemAsEnd` refused |
| The paid keys taken as decided | 2 | 4 | `not-less-paid`, `PaidTaken` refused |
| The position taken as the route | two steps | one step | `not-as-route`, `PresetKept` refused |
| The weight read as "may still win" | 4 | 0 | `not-may-win`, `HaltedAsHopeful` refused |

Four refused files, each with an accepted twin. With no unit paid the first two mistakes don't show (`unnoticed`). A test needs a block that is paid in part.

## 5. Limits

- **The word must cover the plan.** If a key is left out, the sum is no longer the number of rows. `not-covered` has the smallest case: 2 against 0.
- **The weight counts what halts.** Under a guard that no row satisfies nothing can be won, and the weight is the same.
- The number of visits is about the walk along the items. Each visit also computes `need`, which compares the keys of the word with the decisions. That work isn't counted here, and neither is the building of the account.
- CA19B's plans, and one fuel for the whole run. After CA20D's `resume` with one amount for all items the result is an account again, so the theorems apply to it.
- The weight depends on the caller's word: a key that the plan doesn't draw doubles it (`other-words`).

**Recommendation:** a client that reports how much of a search is undecided can use `halting`, and needs no table. Nothing is proposed for the shared code.

## 6. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=cf83846ae29528ce7e2e739ab03a8aba67974fe8 agda/scripts/check.sh` | Passed, all eight parts, in 40 minutes. The four refused files fail with the error and text they name |
| `agda/caf2/run.sh roots $(cat agda/ca22d/roots.txt)` | Passed. The six modules reach only the core's builtins |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole. None declares a primitive or binds a builtin.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 4, by reduction inside Agda. **Measured:** nothing.
