# Report: step REP40 (labels at the call instead of the definition)

26 December 2026 · Claude for Timothy Barbour · Brief [REP40](../TASK-LEAN-AFTER-692.md) · Base `7377f536` · Lean 4.36.0 · New module `Cleap/Bridge/REP40Calls.lean` · Tests `Cleap/Tests/REP40Uses.lean` · Trace [REP40](../trace/REP40.md)

## 1. Answer

**Name a draw by the call and its label in the definition.** In [REP31](REPORT-REP31.md) a label names a place in the text. A definition that is called twice has one text and must draw twice, so its labels alone aren't enough.

I added one construct to REP31's language: a call, at a labelled place, of one closed definition. The definition is a REP31 program. It can't contain a call, so it isn't recursive.

* **Two calls never share a name**, and a call never shares one with the program's own draws (`calls_apart`, `own_apart`).
* **A program with calls has a translation to REP31's labelled terms** (`Call.expand`). It gives the same search term at every fuel and supply, the same world, and the same results with their number and order (`Call.lift_expand`, `world_expand`, `outcomes_expand`).
* **So REP31's count holds with calls** (`Call.count_ways`). The labels must differ among the draws of the definition, among the program's own draws, and among the calls. The other premises are REP31's: a result that is read, one unit of fuel, and a node budget that sufficed.

**A reused label turns two calls into one, silently.** For every definition and every use, the two programs have the same term (`Call.reuse_is_sharing`).

**The generator names calls this way in three queries** that I tried, at every fuel and supply (`generated`). This is no claim about the generator in general, and I didn't edit it.

**Axioms.** `propext` and `Quot.sound` at most, pinned for the headline theorems. `calls_apart` uses none.

## 2. The names

A program runs at a supply `s`. Its own draw `k` is named `k :: s`. The call at place `c` runs the definition at `c :: s`, so the definition's draw `k` is named `k :: c :: s`.

REP31's labels are plain numbers. To write out the calls, take a number `w` above all labels. A number below `w` is a label of the program, and `w · (c + 1) + k` is the label `k` in the call at `c`. Division by `w` gives the parts back, so no two names meet (`split`). If `w` is too small, they do (`no_room`).

A draw and a call may have the same label: `1 :: s` and `0 :: 1 :: s` differ (`draw_and_call`).

## 3. Two calls, one call, one label

Suppose that the definition gives `true` in `a` ways and `false` in `b`. In how many ways do `x` and `y` differ? The formulas are theorems for every definition. The numbers are for a coin (`a = b = 1`) and a loaded draw (`a = 2`, `b = 1`).

| Program | The source says | Coin | Loaded | The search finds |
| --- | --- | ---: | ---: | --- |
| `let x := f; let y := f`, two places | `2ab` | 2 of 4 | 4 of 9 | the same |
| `let x := f; let y := x`, one call | 0 | 0 of 2 | 0 of 3 | the same |
| two calls with **one label** | `2ab` | 2 of 4 | 4 of 9 | **0** |

The third row is `Call.reuse_differ`. The check `Fresh` refuses that program.

## 4. A name isn't a decision

**A call in a branch that isn't chosen has names, but the search never decides them.** The world lists the names, and the paths list the decisions.

* `let b := free; match b with | true => f | false => f` with a coin has three names. Each path makes two decisions, and its answer stands for both ways to draw in the other branch (`unchosen`): four answers for eight assignments.
* With a constant condition the term is that of the chosen branch alone (`Call.unchosen_same`). The other call's draws are still in the world, so the ways are multiplied by the number of ways to make them (`Call.unchosen_ways`).

**One label for two calls in branches that exclude each other** is a special case (`exclusive`). No path meets both calls, so the answers have the right values. But the name is in the world twice, and the count is 2 where the source has 4. So fresh names are needed for the count even where the answers don't need them.

## 5. Why recursion would need more

Here each place in the text is one invocation. That is why a finite list of labels, checked once, is enough. A definition that calls itself breaks this in three ways.

1. **A place no longer names an invocation.** The same place runs once on each level. The name must hold the whole path of calls, `k :: c :: c :: … :: s`, and `Fresh` can't be read off the text.
2. **The list of names grows with the fuel.** The world of REP31's count would depend on the fuel, and without a bound on the depth no finite world would do.
3. **Fuel isn't one unit any more.** Here one unit reaches every result. A recursive program has more results with more fuel.

The test `recursion` shows only the names: passing on the supply gives a new name on each level, and starting again from the same supply gives one name for all.

**A definition that calls another one is fine**, to any fixed depth. Write out the inner calls first: the result is a REP31 program, and it is a definition again (`nested`). Two calls of a definition that calls a coin twice have four names and 16 assignments.

## 6. What isn't proved

* **One definition, without arguments.** A definition with arguments would share the caller's terms. REP31's `let` covers that when written out, but there is no theorem here.
* **The labels are given.** `Fresh` checks them. Giving them out belongs to step REP35, on which nothing here depends.
* **A mistake inside the definition stays.** If its own labels clash, every call has the mistake (`bad_definition`).
* **One round, no bound on the nodes**, as in REP31.
* **Trusted:** Lean's kernel, and `Call.outcomes` as the meaning of the source. It says that every call draws anew.

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail` (2,317 jobs), `lake build --no-build --wfail`, `lake test` (43,257 declarations audited), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `import-bounds.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP40Uses
```

**No shared file changed.** Both modules are registered as examples. The test's generated queries have their own pin files.
