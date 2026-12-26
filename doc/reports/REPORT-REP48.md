# Report: step REP48 (equalities between bits as one pattern, or a contradiction)

26 December 2026 · Claude for Timothy Barbour · Brief [REP48](../TASK-LEAN-AFTER-726.md) · Base `cf83846a` · Lean 4.36.0 · New modules `Cleap/Bridge/REP48Pattern.lean`, `REP48Normal.lean` · Tests `Cleap/Tests/REP48Patterns.lean` · Trace [REP48](../trace/REP48.md)

## 1. Answer

**One pass over the constraints is enough.** `normalise` takes a finite list of equalities between bits, tests of bits and tests of constructors, over the unknowns of [REP37](REPORT-REP37.md). It returns one pattern, or a contradiction.

* The pattern's inputs are exactly those that satisfy the constraints (`normalise_some`).
* A contradiction is returned exactly if no inputs satisfy them (`normalise_none`).
* Two places have the same name exactly if they have the same bit in every solution (`same_class`), so there is one name for each free class. A place has a literal exactly if every solution has that bit there (`fixed_iff`).
* Two free assignments give the same inputs exactly if they agree on the names that occur and on the open unknowns (`inst_unique`).
* So the number of solutions is `2 ^ names * 5 ^ open unknowns` (`count_normal`), compared with REP37's list of all inputs.

**Axioms.** `propext` and `Quot.sound` at most, pinned. No search and no runtime appear in this step.

## 2. How it works

**A place** is an unknown bit, or the first or second bit of an unknown of the type `none | two (a b : Bool)`. **A constraint** says that such an unknown is `none`, that it is `two`, that two places have equal bits, or that a place has a given bit.

**A pattern** has an entry for each unknown. A bit is a literal or a name. An unknown of the larger type is open, `none`, or `two` with a literal or a name for each bit.

**A name is one of the places in its class.** That is the one idea that the proofs need. In a solved pattern each name stands at its own place (`Solved`), so its bit can be read off the inputs, and no separate table of classes is needed. Joining two classes replaces one name by the other, or by a literal, in the whole pattern. The place of the replaced name then says what it was equal to, so nothing is lost (`subst_adds`).

## 3. Assumptions

* **Scoping.** A constraint that names a bit below `none` **doesn't hold**. So an equality or a test of such a bit also says that the constructor is `two`. An equality of a place with itself isn't trivial for this reason: it leaves 4 of 5 values (`reflexive`). This is what a program of REP37's language says, where a bit can be named only in the branch that has it.
* **Inhabitation.** Both types have values, so every pattern has an input. That is why a pattern is never returned for constraints that contradict each other. With an empty type this would need a premise.

**The constraints as a program.** `guard cs` writes them in REP37's language. It gives `true` if they all hold and no result otherwise (`eval_guard`). So REP37's `ways` of this program is the same number (`ways_guard`).

## 4. The examples

The unknowns are a bit `b`, `t` of the larger type, a bit `c`, and `u` of the larger type: 100 inputs. Each count is taken from the pattern, from the list of all inputs, and by REP37's `ways`.

| Constraints | Pattern for `b`, `t`, `c`, `u` | Solutions |
| --- | --- | --- |
| none | `x`, open, `y`, open | 100 |
| `b = c`, `c = t.1`, `t.1 = t.2` (a chain) | `x`, `two x x`, `x`, open | 10 |
| the same chain in another order, with one equality more | the same up to the choice of `x` | 10 |
| `t` is `two` (its bits are unused) | `x`, `two y z`, `w`, open | 80 |
| `b = t.1`, `t.1 = true`, `b = u.2` (a class with a literal) | `true`, `two true x`, `y`, `two z true` | 8 |
| `b = c`, `c = b`, `b = b` | `x`, open, `x`, open | 50 |
| `b = true`, `b = t.1`, `t.1 = u.2`, `u.2 = false` | contradiction | 0 |
| `t` is `none`, `t.1 = true`, in either order | contradiction | 0 |
| `t` is `none`, `t.1 = t.1` | contradiction | 0 |

## 5. Broken controls

| Broken | What happens | Test |
| --- | --- | --- |
| Count the places instead of the names | the chain has four places and one class | `places` |
| A pattern that isn't solved: two bits with each other's names | the formula says 1, and there are four inputs | `crossed_counts`, `crossed_unsolved` |
| Ignore a bit that isn't there: "if `t` has a first bit, it is true" | 3 of 5 values, and no pattern counts 3 | `no_vacuous` |

The last one marks the boundary. A condition on a bit that may be missing needs one pattern for each constructor.

## 6. What isn't covered

* **Equalities between two unknowns of the larger type.** REP37's language has them. Here they would need a name for a whole open unknown. I expect that the same method works, with a second kind of name, but I haven't tried it.
* **One level of bits.** For nested types the places would be paths.
* **Which place gives its name to a class** depends on the order of the constraints. The solutions, the classes and the count don't.
* **Cost.** Each join goes through the whole pattern. Nothing was timed.
* **No runtime claim.** The runtime's maps aren't mentioned, and I didn't use REP41, which hadn't landed.
* **Trusted:** Lean's kernel, and `sat` with the list `Inputs.all` as the meaning of the constraints.

## 7. Recommendation

Use names that are places when a runtime path is compared with a pattern. A path's equality entry also points from one place to another, so the comparison needs no table of names. I propose no change to the library.

## 8. Checks and reproduction

On the base above, all with success: `lake build --wfail` (2,363 jobs), `lake build --no-build --wfail`, `lake test` (43,257 declarations audited), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP48Patterns
```

**Shared files changed:** none by hand. The three modules are registered as examples, by a file each in `Audit/examples/`. No production, CI, command or policy change.
