# Report: step M111 (what the kernel computes once, and what compiled code computes once)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-928.md`, M111 (PR 976) · base: aa683e36 (#920), Lean 4.36.0 · module: `Cleap/Bridge/M111Share.lean`, which needs nothing else · tests: `Cleap/Tests/M111Tests.lean` · trace: `doc/trace/M111.md` · the expectations were written down before the counts, in `scripts/m111/PROTOCOL.md`

**The kernel shares by the term, compiled code by the place.** The kernel runs a search once for each different term, wherever it stands in one declaration. Compiled code runs it once for each call that is reached, and joins equal calls only within one function.

So the same change can save half the time compiled and nothing in the kernel, or the other way round:

- **Two questions in two functions** (`apart`): one search in the kernel, two compiled.
- **The same test, written out as a function** (`wrapped`): two searches in the kernel, one compiled.

A study: no table and no command changes.

## 1. One search, written in fourteen ways

`search` looks at `n` numbers and returns two things: the greatest one that passes a test, and how many it looked at. No number passes, so each search looks at all. All fourteen ways give the same number. That is proved (`way_eq`), so only the cost can differ.

How many searches are run:

| Way | Kernel | `Meta` | Compiled |
| --- | ---: | ---: | ---: |
| one field, one binding, a pattern match, a continuation | 1 | 1 | 1 |
| two calls in one function | 1 | 1 | 1 |
| … the second with `n + 0` for `n` | 1 | 1 | 1 |
| … in two functions | 1 | 1 | **2** |
| under a binder that runs three times | 1 | 1 | **3** |
| a field that isn't used, from another function | 1 | 1 | **2** |
| a branch that isn't taken, given as an argument | 1 | 1 | **2** |
| … bound before the branch, in one function | 1 | 1 | 1 |
| the same test under another name | **2** | **2** | **2** |
| the same test written out, `fun k => none7 k` | **2** | **2** | 1 |
| a test that is equal by a proof only | **2** | **2** | **2** |

The counts repeat exactly, and double when `n` doubles. Compiled times agree with them to 4%, except for the continuation: one search there takes twice as long, because each step makes a function value.

## 2. What decides it

- **How it is written doesn't matter to the kernel.** A binding, a match, two calls and a continuation cost the same, within 12% of the heartbeats.
- **Which term it is does matter.** `n + 0` is no problem: it is reduced to `n` in the first step, and from there on the terms are the same. Another name for the test stays in every step, so nothing is shared.
- **An equality that needs a proof helps only if it is used.** Checked by computing, `provedTest n = n` takes two searches. With the theorem `provedTest_eq` first, it takes one, at the cost of `twoCalls`.
- **A part can still be shared.** With the test that is equal by a proof, the search runs twice, but the test only once for each number: its inner term is the same in both.
- **Nothing is kept from one declaration to the next.** Two theorems about the same search take two searches.
- **Reducibility doesn't matter to the kernel.** Marked reducible or irreducible, the count is the same. `Meta` at its usual setting is stuck at an irreducible search, and with all definitions open it counts as before.
- **The kernel and `Meta` compute only what is read.** Compiled code computes every argument of a call. In one function the compiler moves an unused search into its branch.

`Meta` takes three times the heartbeats of the kernel, and about twice the time.

## 3. What this is good for

| Goal | What to do |
| --- | --- |
| A faster check by the kernel | make the terms the same: one name, the same arguments. If they are equal only by a proof, rewrite first. Keep it in one declaration |
| A faster program | make one call: return a record, and read it in one function |
| Both | return a record, and pass on the same term everywhere |

This agrees with step M102, where a saving of repeated searches in compiled code didn't show in the command. **It doesn't prove that this was the reason there.** This search is small, and I didn't trace the command's.

## 4. Expectations

**All expected numbers of searches came out.** One thing was wrong: the unit. At first I counted the calls of the test, and in one row they say 1 where there are two searches (section 2, the fourth point). `PROTOCOL.md` says what was changed.

## 5. Checks

| What the brief asks | Evidence |
| --- | --- |
| A minimal reproduction, two projections of one record | `M111Share`, without imports |
| One binding, two source calls, an explicit continuation | `bound`, `twoCalls`, `continued` |
| The same results, fixed | `way_eq` |
| Reducibility; inputs equal by definition, or by a proof only | section 2 |
| Kernel, `Meta` and compiled calls apart | section 1 |
| An unused projection, a failing branch | `unused`, `branchArgument`, `branchBound` |
| M82 and M84 untouched | the diff |

**How it is counted:** the kernel and `Meta` count the definitions that they unfold, and this counter is part of Lean. For compiled code `callgrind` counts the calls. In `sameTest` and `provedTest` the compiler merges the test into another one, so only their steps are counted.

**Fixed in a test:** six of the kernel's counts stand in `M111Tests`, so a later version of Lean shows if it shares less.

**Command:** `scripts/m111/run.sh DIR`, about a minute. **Raw data:** `count.tsv`, `calls.tsv`, `times.tsv` and `summary.txt` in `scripts/m111`.

**Machine:** a cloud container with 4 processors and 15 GB, doing nothing else during the timing.

**Axioms:** `propext` and `Quot.sound` at most. **Trusted for the counts:** Lean's own counter and `callgrind`.

**Not shown:** that the kernel always shares equal terms. I counted closed terms of one size and shape, and didn't look into its store.
