# Report: step V26 (evidence as one checked result)

23 December 2026 · `doc/TASK-V26.md` · All three parts done.

Step V24 lets a proved obligation lift refusal G3 for `List.filter`'s class, and step V25 settled who may offer the proof. One decision stayed trusted: the statement of what has to be proved. This step makes a wrong statement harder to get past the validator, and gives a later rule for lists the data that the proof is about.

**The answer to T3.** If the trusted function drops a call site, the validator now finds it, because it reads the unit's sites itself. It doesn't find a function that keeps the site and says that its call never runs. Section 3 has both.

## 1. What changed

- **One result (K1).** `PairGen.CheckedUnit` has the unit's level, the term, the table of operations, the sites in order, the statement and the theorem's name. Its constructor is private to `PairTarget.lean`, so other files can't build one or change one (tested). `checkedUnit G` gives it, and `G3Exception.proved` holds it.
- **How it is filled (K2).** The class's function hands over the term, the table and the sites beside the statement. The validator checks that the statement mentions that term and that table. It reads the sites from the level's unfolding equation, with a reader that knows no class, and compares them. The sites in the result are the validator's own. Nothing is taken out of the theorem's type.
- **How long it holds (K3).** `checkedUnit` works everything out again at each call. Lean can't tie a value to an environment, so this is a rule for the caller, written at the definition.
- **One dispatcher (K4).** `V24Checker.classes` lists the classes, now one. A unit that fits none is refused, with each class's reason. One that fits two is an error.
- **The ordinary comparisons (K5)** take and print what they did.

## 2. What is trusted

As in REPORT-V25 section 2: the validator, the class's obligation with the readers under it (`V24Decide.reading`), Lean's kernel, and the register of generated proofs. The dispatcher only chooses the class. No earlier check was removed, and three slips of the trusted function are now caught that weren't: a statement about another term or table than the unit's, a site left out, and a site too many.

## 3. The attacks

**Another unit of the same name (T2).** Each unit is declared in an environment of its own, and the first one's theorem is offered to it.

| The other unit | Does the kernel take the theorem there? | The validator |
| --- | --- | --- |
| One site changed | No | Refuses: another term is read |
| Two sites exchanged | No | Refuses: another term is read |
| A binder that shadows one of the same name, with a call of its own | **Yes** | Refuses: another term is read |
| A matcher that runs its first arm twice | **Yes** | Refuses: the matcher isn't the class's |
| `List.filter` with its arms exchanged, lifted | No | Refuses the old theorem. Builds the obligation anew, and accepts its proof |
| A lifted unit with a shadowed binder | No | The same |

In the two rows with "Yes", no value differs and only the number of runs does. There the theorem is valid for the other unit, and the refusal comes from reading that unit again.

**A mutant of the obligation (T3).** The unit `discard` makes a recursive call and throws its result away, so no equation shows the call. Each mutant's statement is true, and the kernel accepts its proof.

| The mutant | Result |
| --- | --- |
| Drops the call from the term, and so from the sites and the statement | Caught: its sites aren't the ones in the unit |
| Drops it from the statement alone | Caught: the statement doesn't mention the term handed over |
| Drops it from the term and the statement, and still lists its site | **Not caught** |
| Keeps the site, and says that the call is delayed and never run | **Not caught** |

The third needs two faults that agree, since `V24Decide.stated` computes the sites from the term. The fourth needs one. What finds it today is inside the trusted function: the arm written from the term has to be the unit's own, expression for expression (`decideArm`). **To find it in the validator, the validator would have to make that comparison itself.** Each class would then hand over the arm written from its term, and the validator would compare it with the unit's. The writer would be trusted in place of the whole decision. This is a proposal for the design, and isn't done here.

**A theorem that the kernel rejects.** Lean checks theorems in the background, and a rejected one is in scope meanwhile. The validator refuses it already, because it looks for axioms in the kernel's own environment, where Lean has put an axiom in its place. A test now pins that.

## 4. The tests for step P24

- **T4.** A guarded call that is bound twice with the same text posts at two keys, and no value shared in the key proof holds both calls. Bound once and read twice, it posts at one key, and the proof shares it.
- **T5.** The first attempt at a key proof fails after it has assigned a metavariable. The proof found after it is the same expression as the one that the last attempt finds alone.

## 5. What the rule for lists can take

From `checkedUnit G`, in the environment where it emits: the term and the table as closed expressions, to put into its own statements; the sites, each with whether the call is the recursion's; and the theorem's name, whose type is `statement`. The term is an expression, and not a value of type `Tm`. A rule that has to compute on it takes `V24Decide.decideUnit`'s term, and can compare the two with `quoteTm`.

A second class is one more entry in `classes`, with a test of its form and a trusted statement.

## 6. Deviations and choices

1. **The validator compares the sites, and doesn't only pass them on.** The brief asks for the sites in the result. Reading them in the validator goes a little further, and is what answers T3.
2. **The term and table are handed over in a proposition, `G3Stated`.** An elaborator returns one expression, and it is the way to a class's function without unsafe code (REPORT-V25 section 3).
3. **`V24Exception.lean` was edited** where it builds checkers by hand, since they now hand over data. Its pinned output is unchanged.
4. The brief gives the path `Cleap/Bridge/PairTarget.lean`. The file is `Cleap/Meta/PairTarget.lean`.
5. **`V18Tests.lean` has one more pin.** Its list of the levels on which production and the validator by records differ gets the new test program `discard`, which G3 refuses.
