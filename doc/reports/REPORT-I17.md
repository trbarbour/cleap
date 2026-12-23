# Report: step I17 (Lean 4.25.0 to 4.36.0)

23 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-I17.md`, which carries out `doc/TASK-LEAN-4.37.1.md` · Trace `doc/trace/I17.md`

Part 1 is PR 355, on 4.25.0. Part 3, the port, is PR 356 (`main` at 8b9a014). Stage B (4.37.1) waits for a decision on L13.

## 1. Summary

- **The whole tree builds on Lean 4.36.0**, and every check passes. Nothing was given up (U12): no guarantee is weaker, and one is stronger.
- **The audit sees what it saw.** The same 27,573 generated constants and proofs, all examined, all met. None of the 1,469 definitions under the names of lifted functions uses an axiom; on 4.25.0 one used `propext`.
- **The dangerous changes were silent.** Four things in newer Lean make a reader of definitions see less, without an error: bodies in auxiliaries, theorems whose value isn't given, extensions that aren't loaded, names that hygiene changes. Section 3 lists them. Each now either works or is an error.
- **Modules didn't get the help we expected from 4.36.** A lemma that a proof asks for is still written to the public file. All sixteen private lemmas of step I15 stay (section 5).
- **It is faster than it was.** After an edit near the root the rebuild on one machine takes 512 to 514 seconds instead of 832 to 915. CI's required checks on a cold store took 16 minutes, against 24 for PR 355, and the full comparison of the memos 6 minutes a part instead of up to 21.

## 2. Semantics

| What | 4.25.0 | 4.36.0 |
| --- | --- | --- |
| Answers of every test program | pinned | the same pins |
| Q16: one shared call; two calls (`Cleap/Tests/Q16.lean`, T3) | {0, 2}; {0, 1, 2} | the same |
| Generated evidence, program by program (T4) | 27,573 pairs | the same pairs |
| Programs without keys, with each cause | 296 | 296, the same causes |
| `t4_large`, the largest reduction in the kernel | 1.6 GB | 1.8 GB |

No program lost evidence and no expectation was made weaker (U8). In the trial seven had been: two faults caused them, and both are repaired (the uses of a body, and a hypothesis found by its name).

63 pins of messages and lists changed, and 17 of the audit's own. The trace has a table by cause. The largest groups are Lean's new auxiliaries (23) and its wording (14).

## 3. Trust

**Axioms.** No pin gained `Classical.choice`, and `sorryAx` is in none. Six pinned theorems gained `propext`, since their statements use core's look-up in a list; four gained `Quot.sound`, through `funext`. In computations nothing is new. To keep that so, we now have our own look-up by position, equality of strings, integers and IDs, and printing of lists, pairs and integers (`KicsLean/Nth.lean`, `Instances.lean`, `Printing.lean`). Those for printing are proved equal to core's.

**Where axioms come from in 4.36.0.** Nearly always from one place: the compiled form of a `match` in core tests the constructor's position in a bit mask, and `Nat.bitwise` is defined with `propext`. So `List.getD`, `Format.joinSep` and `l[i]?` have it. Our own matches don't, because of `backward.match.sparseCases = false`. That option is a debt: if Lean drops it, L13 needs a decision.

**What a reader of definitions no longer sees by itself.**

| Change in Lean | What it would have cost | Now |
| --- | --- | --- |
| The body of a recursive definition is in `f._f` | Calls not seen, so evidence left out | `Cleap.Meta.bodyUses` goes through each known auxiliary and refuses an unknown one |
| `ConstantInfo.value?` is `none` for a theorem | Walks over proofs end at the first theorem. **The count gate would have seen no proof at all** | `valueOrProof?`; a test |
| Recursion on a number compiles to `WellFounded.Nat.fix` | The audit's list didn't have it | One list, and a test that compiles each kind of recursion and requires a refusal |
| `T.ctorIdx._impl`, an unsafe constant beside each type | All types refused | Accepted by its exact form, and only beside an index that is the constructor's position. Six forgeries are refused |
| Loading extensions needs a permission | An error, so not silent | `Audit/Load.lean` |

**Deliberate failures.** Every fixture that must be refused is refused, in the audit's fixtures, the registration check, the gate, the store and the module checks. CM1, the comparison of the memos with the reference walks for every root, ran on the port's head: all six parts and the cover check are green (T6).

**A compiler that panics.** Lean 4.36.0's compiler panics on one definition of ours, `X` in `G4Query.lean`, whose type is itself computed. A plain local build prints the panic and goes on; CI stops (rule C2b), and that is how it was found. The definition is used in proofs only and isn't compiled now. Nothing else in the tree is affected.

## 4. Build correctness

- The format of Lake's cache changed; the tools read both since step I16. The store's name is `v4`, so no object of the old Lean is taken.
- `scripts/test-lake-store.sh` and the fixtures of the module checks pass on 4.36.0. `experimental.module` is gone everywhere.
- The reader of headers agrees with Lean's parser on 743 files. In 4.36.0 a module imports `Init` twice, once plainly and once for `meta`.

## 5. Modules (T5)

`python3 scripts/module_experiment.py --headers` on both versions. `C` imports `B`, which imports `A`; every edit is of `A`. After each edit the outputs equal a clean build's. What differs:

| Edit of A, all files modules | 4.25.0 builds | 4.36.0 builds |
| --- | --- | --- |
| A generator, with the same output | A B, or A B C D with `public meta import` | **A** |
| A proof that asked for an equation lemma and still does | A | **A B C** |
| A proof that asks for one from now on | A B C | A B C |
| A hidden body whose equation lemma a proof asks for | A B C | A B C |

So the first row is a gain for us, since our generators are what we edit most. The second is a loss.

**The brief expected `leak` and `private-leak` to stop failing. They still fail, as they must.** The public file still holds `f.eq_1` for a hidden `f` after a proof with `simp [f]`. The release notes speak of equations needed only inside proofs; for this case we don't see it. The remedy of step I15, a private lemma of one's own, still works, and check CH2 is still needed. **None of the sixteen lemmas can go.**

## 6. Cost

One machine with 4 cores, one build at a time. Each edit is step I14's: a comment line near the top of the file, after a complete build, then `lake build` for everything. Both trees have the same modules, but for two new files on 4.36.0. The chain is the longest sum of module times along imports.

| Edit | Lean | Modules built | Seconds in all | Longest chain | Time taken |
| --- | --- | --- | --- | --- | --- |
| `Cleap/Bridge/Extract.lean` | 4.25.0 | 345 | 2472 | 528 s | 832 s |
| | 4.36.0 | 345 | 1545 | 315 s | **512 s** |
| `Cleap/Meta/Lift.lean` | 4.25.0 | 394 | 2672 | 472 s | 915 s |
| | 4.36.0 | 394 | 1535 | 247 s | **514 s** |

| File | 4.25.0 | 4.36.0 |
| --- | --- | --- |
| `AuditEqual` | 153 s | 43 to 45 s |
| `AuditAll` | 82 s | 74 s |
| `A7Tests` | 85 to 92 s | 59 to 60 s |

With nothing changed, `lake build` takes under half a second on both.

CI's runner, one run each, on heads that rebuild nearly everything. PR 355 (4.25.0) kept a part of its store, and PR 356 (4.36.0) had none, so the comparison favours 4.25.0:

| CI | PR 355, 4.25.0 | PR 356, 4.36.0 |
| --- | --- | --- |
| Modules built; seconds in all; chain | 671; 3109; 464 s | 730; 2287; 354 s |
| The build job | 16 min | 13 min |
| From start to "all green" | 24 min | 16 min |
| The full comparison of the memos, longest part | 21 min | 6 min |

The first figures of the port, a cold build of everything on 4.36.0, are 13 minutes on the local machine. Why it is faster wasn't studied. `AuditEqual` walks environments, and no proof in it changed, so there it is Lean's own library and compiler. These are single runs; the differences are much larger than what two runs of one tree usually differ by.

## 7. What cost most

1. **Axioms that come in through core**. They show only at the end, in a pin or in the audit, far from their cause. Two small tools found them: one prints the shortest path from a constant to an axiom, the other lists the constants that have an axiom while their parts have none.
2. **`t4_large`.** The kernel compared the same half-evaluated IDs again at each argument, ten times as often for each further one. `BEq ID` was `decide (a = b)`; as a plain recursion it costs nothing.
3. **Search for instances no longer unfolds definitions.** Many proofs, and `kernelDecides`, which found no decision where one side of an equation says `L.Cert` and the other its definition.
4. **Order.** The main audit ran only after coverage, and found three causes that needed another full build of a quarter of an hour. It should have run first.

## 8. What is wanted in the design

- **P1.** L13 should say what follows from it: a computation, and a statement of a class or an inductive type, uses our own look-up, equality and printing, and not core's.
- **P2.** L9 and D29 should have the one exception for Lean's tag readers, with its condition.
- **P3.** A rule that a definition is read by `bodyUses`, `usesOf` and `valueOrProof?` only, with a text check for `.value?` elsewhere.
- **P4.** The debt of `backward.match.sparseCases`, and what is done if the option goes.
- **P5.** `leanchecker` comes with Lean now. A replay of the kernel over our files by a second program would be a new control of its own.

## 9. What would make the next upgrade cheap

- Run in this order: `KicsLean`, `BodyUses`, `lake test`, coverage, and only then the clients.
- Build locally with `LEAN_ABORT_ON_PANIC=1`, as CI does.
- Keep the two tools of section 7 in `scripts/`. They were scratch files here.
- Proofs that name what they unfold. Those written so in part 1 needed no change in part 3.
- Pins that don't hold what Lean chooses: hashes of bodies, counts of constants, the wording of Lean's own messages. About forty of the 63 changed pins are of this kind.
