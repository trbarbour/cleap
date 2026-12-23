# Report: step V25 (who may lift the refusal G3)

23 December 2026 · `doc/TASK-V25.md` · All three parts done.

Production refuses a recursion by G3 where one written call could stand for several. Step V24 let a checker lift that refusal for `List.filter`'s class, through a mutable cell that any module could write to. The cell is gone. What a program is granted now depends on the program's environment and on nothing else.

## 1. What changed

- **The policy is an argument (H1).** `PairGen.G3Policy` is `ordinary` or `withException`, and every production check takes one. The comparisons of steps V18, V20 and V22 say `ordinary`. `withoutG3Exception` is gone.
- **The checker is fixed declarations of one module (H2).** With the exception, production looks up `obligation` and `evidence` of `Cleap.Bridge.V24Checker` in the environment that it checks. If one isn't there, the refusal reads as it always did.
- **The checker answers with a theorem's name (H4).** Production accepts the theorem only if it is a registered generated proof, its type is the obligation for the unit as it is now, and its axioms are `propext` and `Quot.sound` at most. The axioms weren't checked before.
- **One look-up for a validation (H7)**, and none for a level that G3 doesn't refuse. A level with both of G3's faults asks once.

## 2. What is trusted (H5)

The first of the two layouts: the checker has two functions. **`obligation` is trusted.** It reads the unit again, compares the arm written from its term with production's, and states what must be proved on the unit's term and table. If it stated something weaker, a true theorem would lift the refusal wrongly. **`evidence` isn't trusted.** It names a theorem, and no name helps without such a proof. The checks of the theorem are in `PairTarget.lean`, beside the validator, and are the same function that steps V20 to V23 use for their evidence. So the trusted part is: the validator, `V24Decide.obligation` with the readers under it (`doc/BOUNDARY-G3.md`), Lean's kernel, and the register of generated proofs. The other layout, a file above both that production calls, would trust the same readers and move the validator's last step away from the validator.

## 3. Decisions taken here

- **The module counts, and not only the name.** Production takes the checker only from the module `Cleap.Bridge.V24Checker`. By name alone, a client that doesn't import that module could declare the name in its own file and grant itself the exception. Such a declaration is refused, with that reason.
- **The checker runs apart.** The state it leaves is put back, so it can't add the theorem that it proposes. It has the usual number of heartbeats for itself, and running out is a reason to withhold the exception like any other. The caller's own count goes on as if the checker hadn't run.
- **An obligation must mention the level.** This catches a slip such as `True`. It is no defence against a wrong `obligation`, which is trusted.
- **"For this unit" is read from the theorem's type**, which names the unit's levels, term and table, and not from the theorem's name.
- **Lean evaluates the checker, as it does every elaborator.** Turning a name into a function needs unsafe code, and the audit refuses that in every module, `PairTarget.lean` included. So the two functions are elaborators of two terms, `g3_obligation%` and `g3_evidence%`. Lean keeps an environment's elaborators in the environment, evaluated and with their types checked. The audit's rules are unchanged.
- **This isn't the registration that H3 rejects.** Any module can register an elaborator for these terms, but production takes only the two declarations it names, and passes over every other. `V25Before.lean` registers one of its own, which Lean uses for the term and production ignores.
- **Files outside the brief's list:** `Cleap/Bridge/V24Supply.lean` calls the validator, so its two calls name a policy.

## 4. Tests

| Test | Result |
| --- | --- |
| T1 | `V25Before.lean` and `V25After.lean`: granted. `V25Without.lean`: today's refusal, word for word |
| T2 | In `V25After.lean`, the environment from before the import is loaded in the same process, after a validation that granted the exception. The refusal is back. In the module's own environment the exception still holds |
| T3 | `V24Exception.lean`: a checker that throws, one that runs out of heartbeats, another unit's theorem, an unregistered theorem of the right type, and one with an axiom more. Each is refused for its own reason. Added: a theorem that doesn't exist, one that the checker adds itself, and an obligation about nothing |
| T4 | Two validations run as two tasks, in the order of steps that broke the cell: each gets its own answer, whichever comes first |
| T5 | A level with a computed site is refused for the site, on evidence that satisfies every check |
| T6 | The four units of step V24 keep their exception. No other level in scope has it |

T2 loads a second environment, so `V25After.lean` needs about 4 GB of memory for a few seconds.

**No program's acceptance changes** (acceptance 2), and no pinned verdict of another step moved.

## 5. For a rule for recursion over a list

- **The interface carries over.** Another class needs a statement of its own and a decision on it; `obligation` would choose between classes by the unit, and the validator wouldn't change. One entry point has to know all classes, which is H3's price.
- **The answer is yes or no.** A rule that pairs a list recursion needs more than a lifted refusal: the term, the table and the sites, to build its proof from. `V24Decide.decideUnit` returns the first two. `G3Exception.proved` keeps the theorem's name, and the rule can read the term from the theorem's type.
- **The rule has to look the exception up in the environment where it emits,** as the validator does. If the rule is in the library, then so is the checker. `scripts/import-bounds.txt` keeps the checker free of tests, but it still imports the readers of steps V20 to V23.
