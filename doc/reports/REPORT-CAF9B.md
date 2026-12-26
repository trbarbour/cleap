# CAF9B: what one import of all roots checks

26 December 2026 · Base `cf83846` · Brief: CAF9B in `doc/TASK-AGDA-CA22.md` ([PR 753](https://github.com/trbarbour/cleap/pull/753)) · [Trace](../trace/CAF9B.md)

## 1. Results

The audit checks all roots through one module that imports them. The question is what that finds and two separate runs, each on a part of the roots, would miss.

1. **Two separate runs miss exactly three refusals of Agda's:** two modules that bind the same builtin, two that declare the same primitive, and two whose names have the same 64-bit hash. This comes from reading the pinned Agda's own source ([section 3](#3-what-agda-compares-across-modules)). It is no formal proof.
2. **The rule of [PR 756](https://github.com/trbarbour/cleap/pull/756) covers the first two.** Under it no audited module binds a builtin or declares a primitive at all, and each part finds that by itself. The third needs only the modules' names, which the verdict has.
3. **I didn't expect the reverse: one import also accepts modules that Agda refuses by themselves.** While Agda checks a module, it has the builtins of everything imported *earlier*, even by unrelated modules. A module can then write the number `3` without importing the type of numbers. Whether it passes depends on the order of the roots.
4. **The study as it is has neither problem.** Together and in two parts, Agda made the same 623 interfaces, byte for byte. No module uses what it doesn't import.
5. **A last import of all roots over the parts' interfaces is feasible and cheap.** For the whole study it took 14 seconds, after both parts were done. It finds two modules that bind the same builtin. It misses two that declare the same primitive.

**So with PR 756's rule, the split loses no check that I can find.** Section 6 has what I recommend.

## 2. The smallest cases

`trial.py cases` makes 19 small studies. The present collector runs on all roots together, in both orders, and on each part by itself ([`cases.txt`](../../agda/caf9b/recorded/cases.txt)).

| Case | Together | Each part alone | Last import over the parts' interfaces |
| --- | --- | --- | --- |
| Two modules bind the same builtin | Refused | Both pass | Refused |
| One binds a builtin, the other part has Agda's own module for it | Refused | Both pass | Refused |
| Two declare the same primitive | Refused | Both pass | **Passes** |
| Two bind different builtins (valid) | Passes | Both pass | Passes |
| Both parts import the one module that binds (valid) | Passes | Both pass | Passes |
| **A module writes a number and doesn't import its type. The other part imports it** | **Passes or is refused, by the order** | Refused | There is none |
| The same, with a text | The same | Refused | There is none |
| A shared module does that, and only one part helps it | The same | One passes, one is refused | There is none |
| Both parts help it | Passes | Both pass | Passes |

In the other ten both ways agree. They include a shared dependency, a part without a root, a cycle across the parts, a false statement, instances that only one part has, and numbers with another meaning in one part. Whenever everything passed, the evidence was the same in both orders, and the parts together said the same as one run.

## 3. What Agda compares across modules

From `Agda.Interaction.Imports` and `TypeChecking.Monad.State` of the pinned Agda 2.8.0.2. When a module is imported, `mergeInterface` adds it to the state. When it must be checked first, `createInterfaceIsolated` starts from a fresh state **plus everything imported so far**.

| What | Depends on | How two parts can know it |
| --- | --- | --- |
| Types, termination, coverage, positivity, universes | The module and what it imports, but for the next row | Each part checks it |
| **Builtins and primitives in force while a module is checked** | **Everything imported before it, in this run** | Section 4 |
| Builtin bound twice | All modules together | From each module's own bindings |
| Primitive declared twice | All modules together, and only while the second one is checked. Loading ready interfaces doesn't compare | The same |
| Module names with the same hash | All modules together | From the list of names |
| Confluence of rewrite rules | All modules together | It can't arise: `--safe` refuses `--rewriting`, and the audit fixes all options |
| Compatible options | Each import by itself | Each part checks it, and the gate compares the options |
| Instances | What is in the scope of the module that uses them | Each part checks it |
| Import cycles | The modules on the cycle | Any part that reaches one reaches all |
| One module in two files | The directories | The collector looks in all of them, for each module |
| Display forms, warnings, pattern synonyms, opaque blocks | Merged without a comparison | They refuse nothing |

The gate has rules of its own that need all modules: every audited file is reached, core imports no support, no module from two places. All of them follow from the parts' facts together.

## 4. A module that borrows

```agda
module B where
data Box {A : Set} (x : A) : Set where
  box : Box x
b = box {x = 3}          -- the type of 3 is never named
```

By itself Agda refuses this: "No binding for builtin ZERO". After an unrelated module that imports `Agda.Builtin.Nat`, it accepts it. The interface then says that `B` imports nothing but `Agda.Primitive`, though its definitions mention `Agda.Builtin.Nat`. A later run that loads this interface accepts `B` in any order.

- **It proves nothing false.** The type is Agda's own, and it was checked.
- **It weakens the evidence.** The audit judges a module by its imports, and here they are incomplete. Core can't get at forcing that way: `Agda.Builtin.Strict` binds primitives only, and a primitive has to be named. With PR 756's rule, only the builtins that the inventory permits can be borrowed at all.
- **It can be seen.** [`Mentions.hs`](../../agda/caf9b/src/Mentions.hs) lists the modules whose names an interface mentions, and `trial.py` compares them with what the module reaches by its imports. It found each borrowing module in the small cases and no other. It would miss a module where the borrowed name appears in no definition.
- **The split is stricter here.** It refuses a borrower whose help is in the other part. That is a safe difference: such a module should get its import.

## 5. The whole study, and a last import

`trial.py whole` checked all 569 roots together, and then the two parts that CAF8's division gives, 240 and 329 roots ([`whole.txt`](../../agda/caf9b/recorded/whole.txt)). Any division would do.

- **Interfaces:** 623 together. Apart 384 and 470, with 231 made twice. All copies of a module are the same, byte for byte, whichever run made them.
- **Borrowed builtins:** none.
- **Work:** 729 seconds together, 483 and 473 for the parts. The three ran at the same time on one machine, so these are no measurements of speed.
- **The last import** loaded all 623 interfaces, 106 MB, checked only the module on top, and took 14 seconds. In CI the files would also have to travel between machines.

**What the last import trusts.** Agda loads an interface if its format, the hash of its source and the hashes of its imports fit. In the trial a changed source, a missing interface and a cut one were each checked again, which the log shows, so a verdict can insist that nothing but the top module was checked. Agda doesn't check that an interface's contents follow from its source. Whoever writes the file is trusted, as the collector is now.

## 6. What I recommend

**Tim approved the third point on 26 December**, and the split was approved before. The gate now refuses a module of either class whose definitions mention a module that it doesn't reach by its imports.

1. **The split can land with PR 756's rule, without a last import.** The rule reports both kinds of double binding in each part. It is also stricter than the last import, which misses primitives.
2. **For the hash of names, nothing.** With about 1,000 modules, the chance that any two collide is below 10⁻¹³ unless somebody constructs it, and then Agda refuses any program that uses both.
3. **For borrowed builtins, a rule for the gate, whether or not the audit is split:** a module's definitions mention only what it reaches by its imports. It would be a few lines in the reader and one in the collector. It changes what the audit guarantees, so it is Tim's decision. No hurry: no module of the study borrows today.

## 7. Limits

- The table of section 3 is my reading of one version of Agda. A new pin needs a new look at those two functions.
- The whole study was built once each way, at one commit.
- No colliding pair of names was constructed.

## 8. Replay

```sh
python3 agda/caf9b/trial.py cases                         # half a minute
python3 agda/caf9b/trial.py whole DIRECTORY ROOTS1 ROOTS2 # half an hour; any division of the roots into two files
```
