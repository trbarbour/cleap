# Report: step REP53 (1,099 tests for six shared fields)

26 December 2026 · Claude for Timothy Barbour · Brief [REP53](../TASK-LEAN-AFTER-754.md) · Base `ebae4568` · Lean 4.36.0 · New module `Cleap/Bridge/REP53Quick.lean` · Tests `Cleap/Tests/REP53Six.lean` · Trace [REP53](../trace/REP53.md)

## 1. Answer

**Yes, the 1,099 tests are enough for six shared fields, and no smaller family meets REP46's condition.** The setting is that of REP46. A closed program gives some bits, the *fields*, in any nesting. An *order* `(g, y, t)` is a client that asks for the fields `g`, then for the result `y`, then for the fields `t`, its *tail*.

1. **The certificate** (`six_passes`). The review's 326 tails pass REP46's condition for six fields left. The kernel computes this.
2. **The theorem about clients** (`candidate_iff`). With REP46's tails for fewer fields left they give 1,099 orders (`counts`). Two pieces that agree in these agree for every client, for up to six bits in any nesting.
3. **The restricted claim** (`candidate_least`). No family that meets the condition is smaller. **This doesn't say that 1,099 is the least number of tests.** A family may decide without meeting the condition.

```text
6 fields:  1 × 326 + 6 × 65 + 15 × 16 + 20 × 5 + 15 × 2 + 6 × 2 + 1 = 1,099
```

**The new tool.** `quick` gives the same answer as REP46's check `covers` (`quick_covers`), ten times as fast for these tails.

**Axioms.** `propext` and `Quot.sound` at most, pinned for the headline theorems.

## 2. The data

The [note](../NOTE-REP53.md) has the tails as text. The test module has this text line by line (`text`), and the same as Lean lists (`table`). `table_read` checks one against the other in the kernel: the table prints as the text, and a reader applied to these letters gives the table. The reader refuses a word with another letter, or with a letter twice (`refused`).

**One detail.** The obvious statement reads `s.toList` for each line `s`. Computing that takes the kernel 12 seconds, since it decodes the string. The library's theorem that `toList` undoes `String.ofList` uses the axiom of choice. So the statement is about the letters that the line is made of.

That the module has the same text as the note is checked by `scripts/rep53/tails.py`, not by Lean. The note was still in PR 811 (`1e021678`) when this was written.

## 3. The check

REP46 compares each wanted list with each tail, for each field `m`. For six fields that is up to 326 × 326 pairs of lists six times.

`fills` goes along the lists instead. It takes the tails that begin with `x`, without the `x`, and asks the same question about these and the fields other than `x`. So it looks at each letter a few times. No encoding of tails as numbers is used, so there is none to trust. `fills_iff` proves that it says exactly that all lists without repetitions are there.

| Check, one run each | Time in the kernel |
| --- | --- |
| REP46's `covers`, five fields left | 2.0 s |
| `quick`, five fields left | 2.4 s |
| REP46's `covers`, six fields left | 55 s |
| `quick`, six fields left | 5.7 s |

For five fields there is no gain. In the module the check is six lemmas, one for each field. All hold under the normal limits. They take half a second each. The whole module builds in about 30 seconds. The longest parts are the comparison with the text (7 s) and the 1,099 orders of the example (6 s).

## 4. What a least list looks like

These are theorems about any number of fields. If a list of tails meets the condition and isn't longer than it must be, then

* without any field `m`, the tails are all lists without repetitions over the other fields, each **exactly once** (`one_each`);
* no tail is there twice, and none has a field twice (`nodup`);
* with three fields or more, no tail can be exchanged for anything else (`no_exchange`). For two fields it can: `ab` and `ba` do the same work.

So the note's request to check each deletion as a sorted list needs no computation of its own. It follows from the certificate and the number 326.

## 5. The construction that fails

The review tried to copy the tails for five fields to each five of the six. That gives 225 tails, and none becomes `abdec` when `f` is erased (`copies_miss`). **No list of 326 tails that has these 225 meets the condition** (`no_extension`). A tail that gives `abdec` is one of seven. Each of them is the same as a tail that is there already, once some other field is erased:

| Tail | Clashes without | with |
| --- | --- | --- |
| `abdec`, `fabdec`, `afbdec` | `a` | `bdeca`, `fbdec` |
| `abfdec`, `abdfec` | `d` | `abfec` |
| `abdefc`, `abdecf` | `c` | `abdef` |

The review lists six cases. The seventh is `abdec` itself, without `f`. It fails as well, so the review's conclusion is right.

## 6. Controls

* **A tail left out** (`without_one`): the list fails without any one of its 326 tails.
* **A tail exchanged** (`exchanged`): it fails if any one is replaced by anything else. This covers a changed letter and a repeated tail, for every tail and every letter.
* **Computed** (`computed`): the last letter of the last tail changed, that tail left out, and the tail before it in its place.
* **Programs** (`swap_same`, `swap_differs`): two fields that wait for one coin can be asked for in either order, checked by all 1,099 orders. With two coins a client sees a difference.
* **Without Lean:** `scripts/rep53/tails.py` counts how often each word comes out when a letter is erased, and finds the same clashes.

## 7. What is left

* **Whether 1,099 is the least number of tests** isn't known. For four fields REP47 (PR 771) has an answer, and for five REP54 asks.
* **Seven fields** would take 1,957 tails for seven left. `quick` should manage that. Finding the tails is the hard part.
* **No use in the command.** The orders are for proofs by hand. No executable procedure changes.
* **Not covered:** clients that choose the next field by what they have seen, results of other types than a bit, and clients that run the piece at each use.
* **Trust.** As in REP29, REP38 and REP46: the theorems are about C6's source language and its translation. That CLeaP's generator is this translation is not proved (REPORT-C6).

## 8. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. One comment in the test module was changed after that, and the module built again. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP53Six
python3 scripts/rep53/tails.py                       # the text in the module
python3 scripts/rep53/tails.py doc/NOTE-REP53.md     # the note, once PR 811 is in main
```

Machine: four cores of an Intel Xeon at 2.1 GHz, 15 GB of memory, Linux.

**Shared files changed:** none. The two modules are registered as examples, each by a file of its own. No declaration is generated. No production, CI, command or policy change.
