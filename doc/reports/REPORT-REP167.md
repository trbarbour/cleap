# Report: step REP167 (read a recursive caller)

29 December 2026 · Claude for Timothy Barbour · Brief REP167 of the work packages after #1379 (`TASK-LEAN-AFTER-1379.md`, #1440) · Base `792233c37b65f754441c27bf58c994f6867b4e09` (`main` with #1437), which has [REP157](REPORT-REP157.md) (#1385) · Lean 4.36.0 · New module `Cleap/Bridge/REP167Read.lean` · Tests `Cleap/Tests/REP167Queries.lean` and `Cleap/Tests/REP167Client.lean` · Trace [REP167](../trace/REP167.md)

## 1. Answer

**For a definition that calls itself on the predecessor of a number, the text with fuel and the proof that the generated program follows it now come from the definition alone.** Step REP157 wrote both by hand.

* **`recursion% f`** reads the text. For the four recursions of step REP157 it is the text that was written by hand (`same_texts`, by `rfl`).
* **`recursion_agreement% f`** proves `Follows`, at fuel 0 and at every successor, for every number tree. It does so for these four and for three more definitions.
* **For an unknown number** the result is pointwise. From fuel d + 2 on, `anySwap` at the number d has the meaning of the text, and before that this meaning or a cut (`anySwap_says`).
* **What it can't read or prove it names.** Eleven messages are pinned.

The brief asked for one definition. The same rules serve all seven.

**Axioms.** `propext` and `Quot.sound` at most, pinned. The reader isn't trusted: the kernel checks its proof.

## 2. How it works

**Reading.** The definition is taken at `zero` and at a successor. A `let` binds a name in the text. An argument that isn't a variable is bound first, and the call gets its name. The body of another definition stands at the place of its call.

**Proof.** The program's body is taken as the generator wrote it, with its `let`s, so a shared expression is gone through once. The rules of step REP157 follow the reading, one for each construct. Nothing is searched.

What the brief asks to track:

| Item | Example |
| --- | --- |
| Argument substitution | `swap a (succ k) b` calls `swap b k x`: the bits change places and one is a draw (`swap_self`) |
| Arguments that aren't variables | `feed k (match x with …)`: the match is bound, and the self-call gets its name (`feed_self`) |
| Distinct draw sites | `swap` draws `x` and `y` in one step, at two places |
| The self-call's fuel | one unit less if the number is unknown, the same if it is known (`self_fuel`) |

## 3. The tests

**Unknown number** (`unknown_rows`), for the numbers 0 to 3 and the fuels 0 to 5:

* With all draws `true`, `swap` has its value at number d from fuel d + 1 or d + 2 on, and is cut before.
* With all draws `false`, `swap` fails at the numbers 2 and 3. That is a real failure, and it shows from fuel 3 on. Below fuel 3 the run is cut.

**Known number** (`feed_counts`). `feedTwo` calls `feed` at 2, with three draws. The text gives 4 times `true` and 4 times `false`, and so does the search at the fuels 1 and 2. At fuel 0 the search is cut.

## 4. What is refused

| Definition | Reason in the message |
| --- | --- |
| `both` with the text of `once`, `gated` with that of `walk` | the first difference, both sides shown |
| `swap` with the text of `walk` | the numbers of bits differ |
| `idle n m b` calls `idle k m b` | **an unchanged argument outside the fragment**: `m` isn't a bit |
| `leap`, a step of two | the match isn't decided by `zero` or `succ` alone |
| `equal` | `=:=` |
| `nested` | another recursion inside |
| `veiled`, `nothing` | no recursion, no definition |
| `calling` | read, not proved: the program of the called `direct` is a match on a parameter with a body of its own |
| `quiet` | read, not proved: without a draw the program takes no place for labels |

## 5. What is not claimed

* The fragment is that of step REP157: one number on which the definition recurses, bits as other arguments, one bit as the result.
* That the reader reads all of the fragment isn't proved. Where it fails, it fails with a message.
* Nothing is counted for an unknown number.
* **First unmet obligation:** a rule for a called definition whose program is itself a match on a parameter. The generator makes one match of the two levels, with a body of its own. A `let` in front of the match avoids it.

I propose no change to the library.

## 6. Checks and reproduction

On the base above, all with success: `lake build --wfail` (3,796 jobs), `lake build --no-build --wfail`, `lake test` (rule R9 checked 110,630 declarations), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP167Client
```

The test file is checked in about 2 seconds on this machine. The three modules are registered as examples, by their own entry files. The generated queries have pins of their own under `Audit/pins`. No library module, command, setting or CI file changed.
