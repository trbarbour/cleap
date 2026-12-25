# The obligation behind refusal G3: what is proved, and what is trusted

22 December 2026 · Step V22.3 (`doc/TASK-V22.md` W4) · For `List.filter` (step V21) and `List.zipWith` (step V22)

Production refuses a unit that hands a function containing a recursive call to a matcher (refusal G3), because one written call could stand for several. Two commands prove, for a unit, what that refusal protects: `#logic_g3_class` (`Cleap/Bridge/V20G3Class.lean`) and `#logic_nested_class` (`Cleap/Bridge/V22Class.lean`). Production refuses `List.zipWith`, and `List.filter` too unless `Cleap/Bridge/V24Checker.lean` is imported: there refusal G3, and no other, is withdrawn for a unit of `List.filter`'s class (step V24, `doc/reports/REPORT-V24.md` section 4). Nothing in the library imports it. This page says what a change of production rests on.

## 1. What the kernel proves

It proves statements about data it is given: the occurrences `B` of a step, before inlining, with their digits.

| Statement | `List.filter` | `List.zipWith` |
| --- | --- | --- |
| On one path, each supply is given to one occurrence | `V21Occ.OnePer` | `V22Zip.OnePer` |
| Independent calls on one path have disjoint supplies, over the whole recursion | `DCall.disjoint` | `Executed.disjoint` |
| The recursion depends on its function argument only at the calls listed | `G3Obl.covers` | `ZipObl.covers` |
| `B`'s meaning, with a table of pure operations, is the unit's `cons` equation | `Erases`, by `rfl` | `Erases`, by `rfl` |
| The unit's other arms, fuel levels and matcher have the class's values | by `rfl` | by `rfl` |

These hold for every fuel, supply, function argument and list. The axioms are `propext` and `Quot.sound`.

**What the kernel does not prove is that `B` describes the unit.** Erasure is not evidence of it. One call whose result is read twice and two calls at one supply have one equation, so the good data erases to the bad unit (`V21Twin.shared_erases_twice`, `V22Twin.sharedRec_erases_twoRecs`). An equation by `rfl` fixes a value, and never how often something ran.

## 2. What the readers assert

These are metaprograms, trusted for the following.

| Assertion | Reader | Defence |
| --- | --- | --- |
| Two calls written in the body are two in `B`, and a bound result and a bound closure are told apart | `V21Read.readBody`, `V22Read.readStep` | Nothing is reduced before it is read. Every mention of the level, the level below, the supply and the function argument is counted against the data (`conserved`), and so is every read of a binding (`bind`) |
| The other arms, the matcher and the fuel level run what they are given as often as the class says | `V21Exact.exactly` | One unfolding is the class's equation term for term, wherever a call or a function it was given is mentioned |
| The body read is the one the unit runs | Lean's unfolding equation `G.eq_def`, read before the equation lemmas inline a binding | None here. A body Lean's elaborator changed before it wrote the declaration is read as changed |
| Compiled code runs what the definition says | none | None here. Merging two equal calls would change no value |
| A returned function comes from the call named | `V22CallRead.readUnit` | Its uses, with the places forgotten, must be the validator's (`sameUses`) |

For `List.zipWith` the calls read are also compared with the validator's occurrences (`V22Read.agrees`), which another reader produces, and those with the lifter's record. The two readers share helpers (`zetaSupplies`, the unfolding equation), so an error there is common to both.

## 3. What the comparison repeats

`#record_compare` and `#nested_compare` read the unit again when they are asked, and say that the refusal isn't needed only if:

1. the validator accepts, and production's refusal is G3;
2. the unit reads as a member of the class now, with its arms, matcher and fuel level as written;
3. the data under the unit's name is that reading;
4. the theorem consulted is a registered generated proof, and its type is this unit's statement on that data.

**This finds stale or misplaced evidence**: a unit that changed after its theorem, another unit's theorem, data that passes the check and isn't this unit's. **It can't find what the reader omits.** The same reader made the data, and would omit the same thing twice. The defences `conserved`, `bind` and `exactly` were each added because a review found an omission, and no second reading had shown it. That is why production doesn't change on a reading, and why `doc/NOTE-G3-LIFTER.md` proposes that the lifter write the occurrences.

## 4. What is not compared: the table of operations

`B` names pure operations by number, and a separate table gives them (`g3Ops`; `nestedOpsNil`, `nestedOpsCons`). `#record_compare` compares `B` and not the table. `#nested_compare` compares both, and reports a different table without withdrawing the obligation. Test T4 (`Cleap/Bridge/V22Tests.lean`) gives the three cases, on a unit with `List.zipWith`'s occurrences and another operation:

| The table under the unit's name | What happens |
| --- | --- |
| The one read | The obligation is proved |
| Another, with the same meaning | The obligation is proved, and the comparison adds "its operations are not the ones read now" |
| `List.zipWith`'s, which isn't this unit's meaning | The kernel refuses the erasure. No theorem is made |

**Irrelevant to separation:** what an operation computes; whether it uses, ignores or repeats a result; the order of its arguments. It receives results already computed, so it can't run a call again.

**Relevant, and checked when the table is read:** an operation mentions only the heads and its results. It never mentions the supply, the level, the function argument or a tail (`addOp`), so it makes no call and hands on no supply. A bound closure run inside it is counted as a call at each run. An operation that hands a closed supply to some other function isn't seen by these rules. The validator refuses it, and both commands and both comparisons require the validator's acceptance.

**Before the class is widened:** an operation that receives a delayed computation, or a function that contains one, could run it again. Such a one is refused today. It would need evidence of how often it runs its argument, as a matcher has.

## 5. Paths

A path is a sequence of alternatives. Where one choice occurs twice, in `List.zipWith`'s two lists for instance, some paths take two different alternatives of it, and a search never runs those. The obligation is proved on them too. It asks for more than a search needs, and never less.

## 6. With a term written first (step V23)

For `List.filter`'s class, `#logic_occurrences` (`Cleap/Bridge/V23Class.lean`) makes the occurrences from the source as a typed term, writes the arm from it, and compares that with production's (`doc/NOTE-G3-LIFTER.md`). What is proved and what is trusted then moves as follows.

| Before, by a reader | With the term |
| --- | --- |
| Two calls written are two in the data; a result and a delayed computation are told apart | By construction of the arm written. That production's arm is the same is compared, as an expression |
| Adequacy needs a class's digits and contexts | Proved once for every term (`den_congr`, `covers`) |
| An omission by the reader isn't found by reading twice | The two accounts start at two ends, the source and the unit. An omission is missed only if both omit the same thing |
| The table of operations is reported and not required (section 4) | It is compared, and a different table withholds the exception |

Still trusted: that the term is the source's meaning; the comparison of the other arms, the matcher and the fuel level with the class's equations (`V21Exact.exactly`); Lean's compilation of the arm, which the kernel checks for its value only; and that compiled code keeps the bindings.

**Two accounts can share an error in what they start from.** The lifter and `sourceTerm` both read Lean's pre-definition of the source. Where Lean has changed that before it is stored, both read the change (`doc/reports/REPORT-V23.md`, finding 2). The one case found is mended in the front end of `@[logic]`, which now compares the body declared with the one written.

## 7. Scope (step V33)

Steps V30 and V31 found that agreement of two texts is no evidence when both are elaborated in the module that asks. An instance or a macro there changed the written unit as it had changed the unit, and could turn the obligation into one about another unit.

Since step V33 the obligation and the written unit are templates, elaborated once in `Cleap/Bridge/V31Templates.lean`, with the unit's names put in. The matcher is compared at a named instance. So for `List.filter`'s class these are trusted: the templates; `V33Statement.statement`, which fills in the obligation; `V31Write.write`, which fills in the unit; the class's checks of the types, the instances and the other arms; the readers; and Lean's unfolding equations and conversion. The scope of the asking module isn't, as far as `V33Tests` has tried it (`doc/reports/REPORT-V33.md` section 5).
