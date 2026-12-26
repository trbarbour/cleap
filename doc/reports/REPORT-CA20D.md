# Report: step CA20D (resuming stopped prefixes in order)

26 December 2026 · Claude for Timothy Barbour · Brief [`doc/TASK-AGDA-CA20.md`](https://github.com/trbarbour/cleap/blob/main/doc/TASK-AGDA-CA20.md), CA20D · Trace [`doc/trace/CA20D.md`](../trace/CA20D.md) · Base `790d90c` · Sources [`agda/clients/CA20D/`](../../agda/clients/CA20D), [`agda/test/refused/CA20D/`](../../agda/test/refused/CA20D)

## 1. Answer

**Yes. A search of CA19B's plans can stop, keep one item for each stopped prefix, and go on later in place.** After more fuel `g` the account is equal, item for item, to that of a fresh run with `f + g` (`in-place`). So the answers, their order and the status are those of the runtime's search with the sum (`as-if-fresh`).

**The flat list of unpaid branches is the ordered account, opened.** CA19B's `stopped` is exactly the branches under the held items, one item after the other (`flat`). Every held item has at least one such branch. So both call the search cut in the same cases (`same-cut`), and the ordered list is never the longer one (`never-longer`).

**A block that is paid in part keeps its progress.** It is one item with the number of units it still owes. Nothing is asked for twice, so there is no replay to charge.

On a family of `d` nested splits with fuel `f < d`, the flat list has 2^d branches and the account holds 2^f items. The same draws written as one block give one item.

All of it is in the verified core. Nothing was compiled or timed.

## 2. The parts

| Module | Content |
| --- | --- |
| `Account` | The part that runs: `account`, `resume`, `resume-all`, `told-by`. No proof |
| `InPlace` | More fuel in place, and the runtime's search |
| `Flat` | CA19B's flat list, and cut detection |
| `Placed` | What the stored position, decisions and debt say is true |
| `Depth` | The counts |
| `Controls` | Closed cases, and wrong ways |

An account is a list of items in the order of the search. An item is a finished block with its answers (`have`), or a stopped prefix (`wait`). A stopped prefix stores three things:

- its **decisions**, with those from before the run;
- its **position**, the route from the root of the plan;
- its **unpaid work**. This is a split on an open key with no unit for it, or a block that owes `suc m` units. So a debt of zero can't be written down.

`resume` needs only the item and the fuel, not the root plan. What comes of an item takes its place. A finished item isn't touched.

It uses these landed definitions: CA19B's `Plan`, `tree`, `solved`, `fixed-word`, `stopped` and `entered-some`, CA18D's `need`, and the runtime's `search`.

## 3. What is proved

For every plan, all fuels `f` and `g`, and all earlier decisions:

| Statement | Name |
| --- | --- |
| **Resuming the account of `f` with `g` gives the account of `f + g`** | `in-place` |
| For any account, also one that is from no run: two resumptions are one with the sum | `resumed-twice` |
| The account tells the outcome of the runtime's search: answers, order, repetitions, status | `runtime` |
| **Resumed and then told is a fresh search with the sum** | `as-if-fresh` |
| CA19B's stopped branches are those under the held items, in order | `flat` |
| Each held item has such a branch, also an item from no run | `some-under` |
| The search is cut exactly if an item waits, and exactly if the flat list isn't empty | `runtime-cut`, `same-cut` |
| There are never more held items than stopped branches | `never-longer` |
| Following a stored position from the root, key by key and bit by bit, leads to the stored plan and decisions. The way there and the paid part of a block have cost exactly `f` | `placed` |

For the depth family, with `d = f + suc k`:

| Statement | Name |
| --- | --- |
| Splits and block have the same tree, so the search can't tell them apart | `same-tree` |
| The flat list has 2^d branches, the account holds 2^f items | `counts` |
| A block is one item, for any width, keys, guards and fuel | `one-item` |

## 4. Partly paid blocks

The brief allows two ways: keep the progress, or charge the replay. I kept the progress, because it is one number. CA19B pays a block as a whole and only then asks the store for its rows. So before that there are no rows that could be lost, and the debt says it all. The proof is that paying in two parts is paying once (`in-two-parts`).

The other way is in the controls. A block of three keys with two units paid is started again. One unit more isn't enough then, and it takes three (`replay-costs`, `not-free-replay`).

The runtime's search itself stops at 2^f prefixes inside such a block. The account has one item for them, because they all owe the same.

## 5. Controls

| Case | Name |
| --- | --- |
| **Two leaves that draw nothing, below one open split.** One prefix stopped, two branches did | `pair-stops`, `pair-counts` |
| **An unaffordable failing subtree before a success on the right.** One answer and a cut, then the same answer and no cut | `hopeless-stops`, `hopeless-seen`, `hopeless-place` |
| **One key twice.** In a block it owes one unit for two bits. Decided on the way, it costs the block nothing | `twins-owe`, `again-goes-on` |
| **A stop inside a block** | `inside-stops`, `inside-goes-on` |
| Two stops with successes between them | `around-seen` |

| Wrong way | What goes wrong |
| --- | --- |
| **New successes at the end** | All are found, in the order 3, 1, 2 and not 1, 2, 3 (`two-orders`, `not-at-the-end`, `AtTheEnd` refused) |
| One entry for each unpaid branch | Two entries for one stopped prefix (`not-flat-counts`, `PerBranch` refused) |
| Drop an item that will never have an answer | The search was cut because of it (`not-only-fruitful`, `Dropped` refused) |
| Resume without the kept decisions | A key that was decided is asked again, and is cut (`not-forgetful`) |
| Start a block again for nothing | See section 4 (`Replayed` refused) |
| A debt of one unit for each draw | Two draws of one key owe one unit (`OwesWidth` refused) |

Five refused files, each with an accepted twin. The smallest case that separates the two orders is a split with another split on its left and a leaf on its right: three leaves and fuel 1.

## 6. Limits

- The account is for CA19B's plans. Every tree is the tree of some plan (`any-tree` there), but such a plan has a block of its own for every path.
- An item stores the rest of the plan, and that is a tree. The counts are of items, not of memory. Nothing was measured.
- Fuel is given to all waiting items alike. `resume` is there for one item, but the theorem about the sum needs the same `g` for all of them.
- The account lists finished blocks without answers too. A client may drop them, but not a waiting item.
- When a block is paid, its rows come from the store at once. There is no pause inside that. CA18F has one for its own machine.
- Nothing from CA20B is used.

**Recommendation:** a client that wants to go on after a cut should keep the ordered account and not CA19B's `stopped`. For a client that only asks whether the search was cut, either will do. Nothing is proposed for the shared code.

## 7. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=790d90cbdaf2f1a57158c51a9e8d1c71c5ebac54 agda/scripts/check.sh` | Passed, all eight parts, in about 50 minutes, with a second whole check on the same machine. The five refused files fail with the error and text they name. After it, `walk` was made to compare keys too, on a review comment. The six modules were checked again here, and CI repeats the whole check |
| `agda/caf2/run.sh roots $(cat agda/ca20d/roots.txt)` | Passed. The six modules reach only the core's builtins |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 5, by reduction inside Agda. **Measured:** nothing.
