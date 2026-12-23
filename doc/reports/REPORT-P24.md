# Report: step P24 (keys for one guarded value read twice)

23 December 2026 · brief: `doc/TASK-P24.md` · design: `doc/DESIGN.md` D41 · code: `Cleap/Meta/Keys.lean` (`triesSides`, `readsGuardedAgain`) · tests: `Cleap/Bridge/P24Tests.lean` · trace: `doc/trace/P24.md`

**Both parts are delivered.** A program that reads one guarded value more than once now has a generated key proof without a choice too. In the existing programs that is `AtomSurface.sharedAtom`. No program lost a proof, and no other program's evidence changed.

## 1. The change

The last attempt at a key proof (step P23) shares every guarded value that a goal reads more than once, and then runs the walk with a region for each side. It was tried only for a goal with a choice. It is now tried also for a goal that reads a guarded value again (`readsGuardedAgain`).

- **What counts (K3).** A closed subterm of the goal's term that occurs more than once, may post, has a type with key lemmas, and isn't in the frame already. "May post" means that it contains an atom or a call of a function with keys. The test is the one by which the attempt itself chooses what to share, so an attempt isn't made where there is nothing to share.
- **Why it is sound (K1).** The lift writes a bound value as one term, with one set of supply sites, at each of its reads. `KeyS.share` is a theorem about any term. Nothing here makes two values one: two bindings with the same text have different sites, so they are different terms.
- **The order (K2)** is as it was: the plain walk, the state restored, the last attempt. The first error is reported if both fail for ordinary reasons. A fault or a limit in the last attempt is reported as itself.

## 2. Tests

| Id | Status | Evidence in `P24Tests` |
| --- | --- | --- |
| T1 | Done | key proofs for `sharedAtom`, `three` (read three times), `inner` (a guard inside a guard), `operand` (read by an atom and by the body it guards). `handed` is the brief's example `add y y`: the first attempts serve it already |
| T2 | Done | `apart`: two guards with one text post two atoms, and its key proof shares nothing. The mutant with one key and two payloads (`two 1 1`) is refused, and `two_clash` proves that it has no key consistency |
| T3 | Done | `P23Tests` is unchanged and passes, and the proofs of P23's four programs are the same |
| T4 | Done | a fault injected at the start of the last attempt (`checkpoint "keysSides"`) is recorded as a fault and leaves no declaration; the retry succeeds |
| T5 | Done | below |

**The comparison (T5).** Step P20's dump of the whole tree (types, values, proofs, and every attempt with its outcome), on main 8b9a014 and on this step. `sharedAtom` gains `L.keys` and `keyCons`. The one other difference is in names: six theorems of `P17Tests` (`rf`, `rfr`) have other generated names for bound variables in their types, and the same proofs. In the pins, one "missing proof" line is gone, and `AtomSurface` has two more proofs. The count of proofs that `AtomPairedGen` states went up by the same two.

## 3. What the attempts cost

Measured in a full build with a temporary change to the generator that isn't checked in. The unit is a thousand heartbeats, Lean's own measure of work.

| | Attempts | Work | The most for one |
| --- | --- | --- | --- |
| The attempts made before step P23, all goals | 5,972 | 270,195 | 3,829 |
| The question whether to try again | 251 | 282 | 4 |
| Tried again without a choice, existing programs, failed | 11 | 668 | 133 |
| Tried again without a choice, `sharedAtom` | 1 | 196 | 196 |

All eleven failures are fixtures of steps P16 and P17, whose subject is a program without a proof. So the condition costs about 0.4% of the walk's work, the gain included. The totals aren't comparable with the table in REPORT-P23, which measured whole attempts on Lean 4.25.

## 4. What is still refused

As in REPORT-P23 section 5, without its line for a guarded value read twice. The reasons are a type without key lemmas, a type parameter, a pair with a pair field, an application of a function parameter, a choice between functions, and a few single cases.

## 5. Deviations and choices

1. **`P18Tests` uses `AtomSurface.freeNP`** in place of `sharedAtom` (K4). Its pin gives its own reason: "no key lemmas: a pair with a pair field". The test needs a program of the older corpus without keys, and any reason serves.
2. **"With a guard in it" is read as "may post".** A value that is a call of a function with keys counts, because the goal doesn't show whether the callee has a guard. Such an attempt can only find a proof or fail.
3. **`AtomPairedGen.lean` was edited** for the count above, which the brief doesn't list.
4. A term written by hand must have the lifter's form for a bound atom, `Bool.L.ofRef (linAtom …)`. The bare `linAtom` has a type without key lemmas and isn't shared. No lifted program has it.

## 6. Proposals for the design

None.
