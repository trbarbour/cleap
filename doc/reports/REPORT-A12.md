# Report: step A12 (a function's binder that is another name for a variable)

doc/TASK-A12.md. Done, in the brief's order. Trace: `doc/trace/A12.md`. `doc/DESIGN.md` is not edited.

**Result.** `.succ (.succ n) => n |> fun k => .succ (f k)` is translated, at any depth, and its generated code is that of the program with `n` written: the test compares the declarations and finds them equal but for the names of bound variables. The answers are the same, and so are the runs of a choice in another argument. The graph is the same by computation.

**The shape (L3).** Lean leaves `(fun k => b) n` of the pipe, with nothing around it. `n |> (f ·)`, `(fun k => b) <| n` and the application written out leave the same. `n |> f` leaves `f n`. The test pins all five.

**One rule was not enough.** `resolveCalls` now carries the arguments of an applied `fun` to its binders, and that made the call acceptable. The graph still differed, for two reasons outside that function, and T1 asks for the same graph. One program in this shape was accepted already, one pattern deep, and had no graph either.

| Cause | Change |
| --- | --- |
| The lifter took any applied `fun` for something that may need a supply. So `f` took one that it never used, and the pairing refuses a recursion that takes a supply | A `fun` applied to variables alone, no more of them than it has binders, asks for none by itself (`onlyRenames`, in `needsSupplyExpr`). Its body is searched as before |
| The reader of the source term kept a `let` for the name, which the direct program doesn't have | It leaves out a name for a variable that nothing uses (`dropUnusedName?`). A name that is still used stays a `let` |

**The redex stays (L5).** `resolveCalls` only writes the variable in the call. `(fun c k => add c (add c (f k))) coin n` runs `coin` once, and the test has the answers.

**The shift (L4, T5).** A name's variable is kept as it is read outside the binder and lifted where it is used, by one function (`underBinders`). The test gives `resolveCallsWith` five wrong shifts and says which of the eight programs notice each. All eight notice no shift, one too few and one too many. A shift that is wrong under one binder alone is noticed by seven, and one that is wrong under five by the eighth. The comparison is with the terms of programs written out by hand.

**What stays refused.** The words of `atCoin`, `atId`, `atSucc`, `atFun`, `passed` and `named` in `A12Tests` were compared with those of `main` at `3b80f159`: they are the same.

| Program | Reason given |
| --- | --- |
| `(coin) \|> fun k => f k`, `(id n) \|> fun k => f k` | Lean's error: no recursion on a part |
| `(n.succ) \|> fun k => f k` | The call isn't one that the level of `succ (succ n)` justifies |
| `n \|> (fun k => k) \|> fun k => f k` | Lean's error for the generated function: a `fun` that gives its argument back is a computation (L2) |
| A `fun` passed as an argument, or named by a `let` | Lean's error |

**No other program of the tree changes.** Of 1,348 lifted functions, 24 hold a `fun` applied to a variable: 23 are tests of this step. The other is `letRedex` of `V18Lams`. It isn't recursive and takes a supply for another reason, so none of the changes reaches it. The pins of every other module are the same.

**Taken out.** The message that `k` is another name for `n` and that `n` should be written has no case left, so it goes with its test, `A11Tests.piped`. `inArg` of `A12Tests` is the same program, now accepted.

**Choices.** A name for a variable that a `fun` or a match binds is resolved too, since a rule about terms should not depend on how much of the term is open. No such call is accepted by the lifter today, so no program shows it. `#message` of `A11Tests` leaves out Lean's lines that give places in the file.

**No proposal.**
