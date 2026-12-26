# Report: step CA21H (going on at halted ends, in place)

26 December 2026 · Claude for Timothy Barbour · Brief [`doc/TASK-AGDA-CA21.md`](https://github.com/trbarbour/cleap/blob/main/doc/TASK-AGDA-CA21.md), CA21H · Trace [`doc/trace/CA21H.md`](../trace/CA21H.md) · Base `c48309a` · Sources [`agda/clients/CA21H/`](../../agda/clients/CA21H), [`agda/test/refused/CA21H/`](../../agda/test/refused/CA21H)

## 1. Answer

**Yes. A halted end of any search tree can keep what it needs to go on, and more fuel replaces it in place.** It keeps the decisions of its path and the open choice that it stands at. After `g` more units the list of ends equals that of a fresh search with `f + g` (`resumed`). CA20C's ends, and the runtime's answers and status, are read off it (`refined-ends`, `refined-search`).

**Each old end's rows are divided among its own new ends.** An assignment that completed a halted end completes exactly one of the ends that replace it, and none of another old end. The proof is a one-to-one correspondence between both sides (`divided-among`, `one-new-end`).

**What had won stays, in the same order** (`wins-order`). New results can come before, between or behind the old ones.

**An unpaid block of CA19B is one entry there and 2^f open prefixes here.** All of them owe the same: the block's price less `f` (`unpaid-block`). So the numbers differ, but the one price tells what each prefix needs. The other way round, one prefix can stand above several unpaid blocks (`one-over-two`).

All of it is in the verified core. Nothing was compiled or timed.

## 2. The parts

| Module | Content |
| --- | --- |
| `Refine` | Ends with residuals, going on, and the theorem about the fuel |
| `Rows` | The partition of a halted end's rows |
| `Block` | Trees with one price, and CA19B's blocks |
| `Controls` | Closed cases, and wrong ways |

An end is a route with a state. The state is `ended`, with a result or with none at a failure, or `open-at δ i l r`. That is the choice between `l` and `r` at the open key `i`, under the decisions `δ`. The residual tree is `choice i l r`, and its first draw is the one that couldn't be paid.

Landed definitions used: CA20C's `ends`, `searched`, `Covers`, `Completed` and `placeC`, CA19B's `follow` and `stopped`, CA18D's `need`, and the runtime's `search`.

## 3. What is proved

For every tree, all fuels and all earlier decisions:

| Statement | Name |
| --- | --- |
| Without the residuals these are CA20C's ends | `projected` |
| **Going on with `g` from the ends of `f` gives the ends of `f + g`**, with residuals, order and routes | `resumed` |
| So for CA20C's ends and for the runtime's search | `refined-ends`, `refined-search` |
| The old wins, with routes and values, are the new ones with some left out | `wins-stay`, `wins-order` |

For a word of keys that covers the tree (CA20C's `Covers`), and every row:

| Statement | Name |
| --- | --- |
| The decisions of a halted end are those of its route, its key is open, and the word covers its residual tree | `kept` |
| **The row completes an end in as many ways as it completes the ends that replace it** | `divided-among`, `old-end` |
| It completes one of these at most | `one-new-end` |

For a block of CA19B with price `need n δ ks`:

| Statement | Name |
| --- | --- |
| Every path through it draws as many open keys as its price says, whatever its guards are | `block-price` |
| **With `suc m` units missing: one entry in CA19B's list, 2^f ends, each halted, each owing `suc m`** | `unpaid-block` |
| Less than what is owed: only halted ends again, and each owes the rest | `owing-less` |
| What is owed, or more: no halted end | `owing-paid`, `enough` |

`too-little` and `enough` hold for any tree with one price, not only for blocks.

## 4. Controls

| Case | Name |
| --- | --- |
| **A halt before a success** | `halt-first`, `halt-goes-on` |
| **A continuation that fails**: no new answer, and the cut is gone | `failing-goes-on` |
| **A split that was decided on the way** costs nothing later | `again-goes-on` |
| The rows of a halted end: four, divided into two and two | `divided`, `others-stay` |
| A block of three draws: 1, 2, 4 and 0 halted ends with 0 to 3 units, and 1, 1, 1 and 0 entries in CA19B's list | `in-one-block` |
| Two blocks under one open split: one halted end, two entries | `one-over-two` |
| One key drawn twice in a block: one unit | `twins-owe` |

| Wrong way | What goes wrong |
| --- | --- |
| **As many prefixes as unpaid blocks** | 2 against 1 (`not-same-number`, `OnePerBlock` refused). With no fuel a single block doesn't show it (`unnoticed`) |
| New results behind the old ones | 3, 1, 2 and not 1, 2, 3 (`two-orders`, `not-behind-all`, `BehindAll` refused) |
| The residual tree without its decisions | It asks again for a key of its own route, and is cut (`not-forgetful`, `Forgotten` refused) |
| The rows of another end | `RowsMoved` refused |

Four refused files, each with an accepted twin. The smallest case for the first line is one block with two different open keys and one unit of fuel.

## 5. Limits

- A halted end stores a tree. For a wide block there are 2^f such trees, where CA19B needs one price. So for plans the shorter account is to be preferred, and these ends are for arbitrary trees.
- The same `g` goes to all halted ends in the theorem. `go-on` takes one end, so a caller may choose, but nothing is proved about unequal amounts.
- The partition needs a covering word, as in CA20C. Without one, a drawn bit of the route isn't in the row.
- `wins-order` says that the order stays. It doesn't say how many new results come between, and `resumed` tells that.
- Nothing was measured.

**Recommendation:** keep decisions and tree together in any halted end. Nothing is proposed for the shared code.

## 6. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=c48309a1e6ad5744a1ea54d5d133a3edde6903cf agda/scripts/check.sh` | Passed, all eight parts, in 74 minutes, with two other whole checks on the same machine and a pause of three minutes. The four refused files fail with the error and text they name |
| `agda/caf2/run.sh roots $(cat agda/ca21h/roots.txt)` | Passed. The four modules reach only the core's builtins |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 4, by reduction inside Agda. **Measured:** nothing.
