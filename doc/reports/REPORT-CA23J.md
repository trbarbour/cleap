# Report: step CA23J (an order of the request, or two demands that forbid one)

26 December 2026 · Claude for Timothy Barbour · Brief: CA23J in `doc/TASK-AGDA-CA23.md` · Trace [`doc/trace/CA23J.md`](../trace/CA23J.md) · Base `ebae4568` · Sources [`agda/clients/CA23J/`](../../agda/clients/CA23J), [`agda/test/refused/CA23J/`](../../agda/test/refused/CA23J), [`agda/ca23j/`](../../agda/ca23j)

## 1. Answer

**Either an order of the requested keys is found, or two paid splits show that there is none** (`Choose.order-or-cycle`). "Order" means that the rows path after path are literally the table of all assignments at the given fuel, as in CA21F.

**The cycle never needs more than two keys.** All paid splits that come after the same number of draws must be on one key. If two of them differ, the same keys are decided at both, so each key is still open at the other split. Each then has to come before the other.

**Such a pair forbids every request,** not only the orders of this one: of any length, with any keys, repeated or not (`cycle-refuses`, `none-chosen`).

**The constraint that the brief suggests is exactly right.** The two lists are the same if and only if each paid split's key stands before every other requested key that is open there (`literal-meets`, `meets-literal`). The second direction needs coverage.

**An order for more fuel works for less** (`with-less`). The other way round is false: the review's tree has an order with one unit and none with two (`not-more-fuel`).

**One pass over the paid splits is enough.** No order of the keys is tried. Repeated keys and keys decided before need no separate treatment.

The operations, theorems and controls are in the verified core. No axiom, no change to earlier modules.

## 2. How it works

`levels` goes down the tree and returns the keys in the order of the draws. At a paid split it has one list from each side and puts them together. The shorter one must be the beginning of the longer one. At the first difference it stops with the two splits that the keys come from.

`arrange` then moves these keys to the front of the request, the first draw first. All positions with a key move together, and the other positions keep their order. So a repeated key stays repeated, and an unused key goes behind the used ones.

**Why two keys are enough.** Suppose that all paths agree on the first d draws. Then the same d keys, and those that were decided at the start, are decided at each paid split that comes next. A second key there is open at the first split, and the first key at the second one.

## 3. What is proved

For all trees, fuels, earlier decisions and requests, distinct keys or not:

| Statement | Needs coverage | Name |
| --- | --- | --- |
| CA21F's condition holds exactly if every paid split takes the first open key | No | `paid-first`, `first-paid` |
| Literal order implies that all demands are met | No | `literal-meets` |
| Demands met implies literal order | Yes | `meets-literal` |
| Either `chosen` gives an order of the same positions, and it is literal, or it gives nothing and there are two opposed splits | Yes | `order-or-cycle` |
| If `chosen` gives nothing, no request of any length is literal | No | `none-chosen` |
| Two opposed splits are two demands, each against the other, if both keys are requested | No | `two-demands` |
| What is chosen has the positions of the request, one to one for each key | No | `arrange-same` |
| Right with `k + f` units, then right with `f` | No | `with-less` |

**Coverage** is needed because no order helps if a paid split draws a key that the request leaves out.

## 4. Controls

| Case | Result | Name |
| --- | --- | --- |
| The review's tree, fuel 0, 1 and 2 | The request as it stands; `x` first; none | `three-chosen`, `three-refused` |
| Its two demands | `y` before `z` and `z` before `y` | `yes-both` |
| The same with `x` decided | `z` first after true, `y` first after false | `three-preset` |
| One unused key | It goes behind the drawn ones. Between them the order is wrong | `unused`, `unused-before` |
| A key requested twice | Both positions go to the front | `twice` |
| A branch that is never entered, with the opposite order in it | It asks for nothing | `unreachable` |
| One side fails at once | The other side alone gives the order | `short-side` |

| Wrong account | Refuted by | Right where |
| --- | --- | --- |
| The first path shows the order | `not-first-path`: it ends before the other keys are drawn | All paths draw the same keys (`first-path-neighbour`) |
| Results that rise show an order | `not-rising-results`: 0, 1, 2, 3 and no order at all | |
| An order for this fuel works for more | `not-more-fuel` | Less fuel (`less-keeps`) |

With a constant result, 7 on all four paths, the results are the same in both lists, and there is no order (`no-order-of-sevens`).

The refused files `OppositeDemands` and `UnusedKeyBetween` each hold an accepted twin.

**Tested by hand, not in CI.** Eight faults were put into copies of the modules, and Agda refused the proofs each time: the request left as it was, the drawn key left out of the list, the longer list forgotten, a key put before its equals, a key not moved, the opposite order not counted against a demand, splits beyond the fuel counted, and drawn keys taken as still open.

## 5. Compiled

[`agda/ca23j/run.py`](../../agda/ca23j/run.py) compares the program with an account in Python that tries **every order of the request** and lists and sorts the rows each time. 16,615 requests agree, with up to five positions.

| Requests | Number |
| --- | --- |
| With an order | 16,168 |
| of these, already in order | 10,073 |
| of these, changed by the program | 6,095 |
| Without any order | 447 |
| of these, with results that rise or stay equal | 288 |
| An order is there, and with one unit more there is none | 156 |

The order of the first path alone fails at 545 requests that have an order. Wherever there is an order with one unit more, the account finds one with less.

**What one request enters,** by GHC's own counting:

| Request | Steps for the order | Keys put side by side | Keys passed while moving | Answer |
| --- | --- | --- | --- | --- |
| 16 keys, 8 drawn in a full tree | 511 | 502 | 212 | An order |
| 64 keys, 8 drawn in a full tree | 511 | 502 | 980 | An order |
| 64 keys, all drawn in a row | 129 | 64 | 6,048 | An order |
| 64 keys, 8 draws in a full tree, only the last path differs | 511 | 468 | 0 | None |

The steps are the paid splits and their ends. Moving is quadratic in the number of keys at most. Nothing was timed: the brief doesn't ask for it. All counts are in [`recorded.txt`](../../agda/ca23j/recorded.txt).

## 6. Limits

- The answer belongs to one fuel and one list of earlier decisions.
- It is about all rows. For the successful rows alone an order can exist where this step finds none, because a failing side has no rows there.
- `chosen` doesn't check coverage. For a request that doesn't cover the tree, the order that it gives needn't be literal.
- That longer cycles are never needed follows from section 1: if no two splits are opposed, there is an order. There is no separate theorem about longer cycles.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the five modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca23j/run.py record'` | As in section 5. By hand, not in CI |
| `agda/caf2/run.sh roots $(cat agda/ca23j/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base ebae456899639f7dd39a180768dd92b1036548c9` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Proved:** sections 1 to 3 without the costs, for all cases. **Tested:** section 4 by computation inside Agda, the first part of section 5 on finite cases. **Observed in compiled code:** entries. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.

No module of this step declares a primitive or binds a builtin.

## 8. Recommendation

1. **Ask `chosen` for the order before a table is made or paged,** if a caller expects lexicographic order. If the answer is nothing, only sorting helps.
2. **Choose the order for the largest fuel that will be used.** It then holds for all smaller ones.
3. **Never take the order of results as evidence.**
4. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
