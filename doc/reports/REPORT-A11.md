# Report: step A11 (a `let` name two patterns deep)

doc/TASK-A11.md. Done. Trace: `doc/trace/A11.md`. `doc/DESIGN.md` is not edited.

**Result.** `.succ (.succ n) => let k := n; .succ (two k)` is translated, at any depth, and its generated code is that of the program with `n` written: the test compares the declarations and finds them equal but for the names of bound variables. The graph is the same too, by computation.

**The cause was elsewhere.** The brief names `recCallArgs` in `CaseTree.lean`. That function was used nowhere, and is deleted. The decision is made in `Cleap/Meta/Plan.lean`, which flattens a nested pattern only if every recursive call below it is at one of its own variables. There `k` was a bound name and not the variable `n`.

**There were two readers.** The reader of the source term, behind `#logic_graph`, has a check of its own on the argument (`recCallOf`, `recTwoOf` in `Cleap/Bridge/Extract.lean`), and it refused the name at one pattern as well. Both now ask one function, `resolveCalls` (`Cleap/Meta/LetNames.lean`). So `let k := n; succ (one k)`, which was translated already, now has a graph as well.

**No other program of the tree changes.** Of 1,274 lifted functions, 17 have a recursive call at such a name, all in `A10Tests` and `A11Tests`. The pins of every other module are the same. `two` and `twoTwo` of `A10Tests` were pinned as refused and are now pinned as accepted.

**What stays refused.**

| Program | Reason given |
| --- | --- |
| `let k := succ n; f k` | The call is one below its pattern (step A9), with the call as written |
| `let k := succ (succ n); f k`, `let k := id n; f k` | Lean's error, as before |
| `let k := n; add (f k) (f (id n))` | New: the call `f (id n)` is at a computed value. It used to blame `k`, and Lean's own message would do so too |
| `n \|> fun k => f k` inside an argument | Another name for `n`, as before: write `n`. A function's binder isn't a `let` (L1) |

**Choices.** At one pattern the lifter's code is left as it was, with its `let`, so that no accepted program changes. A `let` whose name is used nowhere after this goes with the name; one that the source itself never used stays.

**Proposal.** Resolve the binder of a function applied to a variable (`n |> fun k => …`) in the same way. It looks like one more case in `resolveCalls`; not tried.
