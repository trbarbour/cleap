# Report: step A9 (a recursion that calls itself one below a pattern of two successors: refused by name)

doc/TASK-A9.md. Both parts are done. Trace: `doc/trace/A9.md`. `doc/DESIGN.md` is not edited.

**Result.** Fibonacci is refused in the user's own words:

> logic: `fib` makes the recursive call `fib (N.succ n)` in the alternative `succ (succ n)`, where the supported argument is `n`. Lean accepts the recursion of `fib`; the present translation has no justification for a call of this shape.

The call is found in the case tree before anything is declared, so Lean's message about termination never appears for this shape, and the name stays free. No program that was accepted is refused now. The two counterexamples that keep the general forms closed are tests.

## 1. What the brief asked to be told

**Which syntactic criterion might discharge F5's law?** For two calls at one argument in one body, these three together:

1. The function called takes no supply. The lifter computes this already for the whole group (`needsSupplyExpr`, recorded as `LiftedFun.supply`), through all callees, bases included.
2. The arguments allocate nothing: they are variables, or terms built from constructors and calls that satisfy the criterion themselves. `same` takes no supply, and yet `add (same coin) (same coin)` gives 0, 1, 1, 2, while binding `same coin` once gives 0, 2.
3. Neither the arguments nor the result are functions. The flag speaks of the function's own group only: `forward h` takes no supply, and applying what it returns does (`Tests.Boundaries.separateForward`, four results).

Then both calls are the same term, at the same fuel, and binding the result once is equal to it by computation (`A9Tests`, two `example`s by `rfl`). Support needs no separate argument, since nothing is allocated.

This covers **duplication only**. For adjacent results computed together, as `fib` would need, two more things are required. A result that was computed at one level of fuel is used where the direct program has another, so a lemma about fuel is needed. And the pair must leave a component alone until it is asked for: `strictPair` asks for both and gives nothing where the direct program gives 0 (`direct`, `strict2`), while `lazyPair` gives 0.

**Which programs of the tree would meet it?** A scan of all 1,136 lifted functions (246 without a supply) for two syntactically equal calls in one definition found 26 such definitions apart from this step's own.

| Definitions | Why |
| --- | --- |
| **`A8Tests.twice`** | **Meets it.** Two recursive calls at `n`, combined by `add`. `source%` refuses it now ("a recursion with 2 recursive calls") |
| `Tests.Q16.disc1` | The two calls of `add` stand in different alternatives, so nothing would be shared |
| `Tests.Boundaries.separateForward`, `V22Lams.oneArgument`, `V22Lams.prefixed` | Fail condition 3: the calls pass and return functions |
| The other 21 | Fail condition 1: the function called takes a supply |

No program of the library itself meets it, only a test of a refusal. So a law would gain nothing for the programs that exist. `fib` with `add` would meet the three conditions too, but it needs the part that they don't cover.

The scan compares calls as they are written, so two calls that become equal only after a `let` is unfolded are not counted.

**The rebuild set and the time.** The change touches `Cleap/Meta/Lift.lean` and `Cleap/Meta/CaseTree.lean`: 462 of 699 modules rebuild, on the graph before I14 (460 for `Lift.lean` alone). On this machine that took about 16 minutes on four cores, plus 5 minutes for what follows `A8Tests`, whose two pins had to change. `Reason.lean` is not touched. The build is green with `--wfail` (906 jobs), and the audit stays below 1,000,000k heartbeats of its 1,500,000k.

## 2. How it is done

`shortCalls` (`CaseTree.lean`) walks the case tree of each function. It keeps, for each variable that is the field of a successor, the chain of variables above it up to the structural argument. A recursive call is short when its argument is some successors on such a variable, fewer than the pattern took off. In the tree, a name for the whole of the inner pattern is already written as the constructor on the inner variable, so both spellings of F2 are one case. The walk sees through `let`.

The position of the call is not in the tree. For the message, `writtenCalls` walks the source, and finds the call with the same binder and the same number of successors, by the binders' origins of step P20.

The refusal is thrown at the end of the group's translation, after every other check and before the declarations. So any other refusal in the same definition comes first, as before (`twoFaults`).

## 3. Choices

- **The call is printed again, not quoted.** `.succ n` in the source shows as `N.succ n`: the lifter has terms and not text. A call through a `let` is shown with the name: `letArg k`.
- **Where the pattern has no name for the supported argument.** With `| succ zero => … | succ p => f p`, Lean splits `p`, and `n` was never written. The message then says "what the patterns of the other alternatives leave of `p`".
- **When the call can't be traced to the source**, tested by the option that erases origins, the message says the same without the call: no generated name is shown there either.
- **Three successors and more** are covered: a call one or two below, from `succ (succ (succ n))`. The brief speaks of two.
- **A successor is any constructor with one field of its own type**, not only that of `N`.
- **`mutual`** can get there: `ev` calls `od (succ n)`. The message names both functions.

## 4. Findings

- **Lists have the same fault.** `| x :: y :: r => adjacent (y :: r)` still gets Lean's message with a generated name (`adjacent.G`). F2 speaks of successors, so it is left, and pinned (proposal P1).
- **A match inside a term.** With `| succ m => succ (match m with … | succ n => f n)` even the call at `n` fails, with Lean's message on `inner.G`. The inner match isn't part of the function's case tree, so no level exists for its variable. The remedy for the user is to write the pattern in one, which is accepted.
- **A name for the supported argument.** `let k := n; f k` fails with Lean's message as well. The call takes off all that the pattern does, so it isn't a short call, and it keeps that message.
- **A pattern `m@(succ n)`** is refused earlier, as before: "is not structurally recursive".

## 5. Tests

`Cleap/Bridge/A9Tests.lean`, except where noted.

| Id | Where |
| --- | --- |
| T1 | `alone`; `fib`; `inArg`; `underLet`, `letArg`; `around`; the `mutual` block `ev`, `od`. Besides: `inChoice`, `scrutinee`, `byName`, `nested`, `twoNames`, `otherName`, `three`, `threeTwo`, `erased`; and `fib` defined again under the refused name |
| T2 | `A8Tests`: no change except the two pins of `below` and `fib`, which now show the new refusal. `elsewhere`, `beside`, `third` are accepted |
| T3 | `grow`: Lean's message. Only its first two lines are pinned, since the rest holds words that `check-forbidden` rejects. Also `inner`, `innerShort`, `adjacent`, `twoFaults` |
| T4 | `calls3`, `pair3`; the same as recursions, `twoCalls`, `oneCall`; `direct`, `strict2`, `lazy2` |

No new command emits a declaration, so there is no new registration or injected-failure test.

## 6. Proposals

- **P1.** The same refusal for lists. `shortCalls` follows successors only; a chain through any constructor with a recursive field would be the same walk, with the other fields compared.
- **P2.** A refusal by name for a recursive call inside a match that is not part of the case tree, which says to write the pattern in one.
- **P3.** No duplication law now: one test program would gain.
