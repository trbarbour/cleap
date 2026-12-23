# Report: step G15 (a match on a free pair, and atoms without a pair)

23 December 2026 · brief: `doc/TASK-G15.md` · design: `doc/DESIGN.md` D34 (not edited) · trace: `doc/trace/G15.md`

**Status: both parts done, in one pull request.** The brief's program has its graph, its claims, and soundness and coverage. Ten of the older programs that were refused are served now. The table of step G12 has 37 complete kinds of 40; it had 36. Axioms: at most `propext`, `Quot.sound`. No `sorry`.

## 1. A match on a free pair (G15.1)

`let p := free; match p with | (x, y) => atom!(x ≤ y) &> (y, x)` has the graph `∃ p₁ p₂, p₁ ≤ p₂ ∧ v = (p₂, p₁)`.

- **What is recognised (Y1).** Three things have to agree. The source binds a second name to a pair variable. The lifted program narrows a root at the top. That root is one that a pair binding of this query allocated, in the binders' order. The shape "one branch" is not enough, and a choice of one alternative written by hand is refused (T6).
- **Why the opening changes nothing.** A well-typed valuation gives the pair's root its one constructor, so the choice always takes its one alternative (`semA_openAt`, `Cleap/Bridge/G15Open.lean`). A `match` spends one unit of fuel, so the program is cut at fuel 0. The readers therefore carry "the fuel is not 0", and coverage uses fuel 1.
- **Once (Y2).** The fields' unknowns are named by the pair's root, so every read of the pair finds the same two. The mutant that gives the second name a root of its own is refused, and so is the one that exchanges the fields in the result only (T2).
- **Demand (Y3).** The source reads the match as a second name, which demands nothing. `unknown_opens` proves that this gives the same results for an unknown pair, also if no field is read. A pair that fails is refused as before (section 4).
- **Also served:** no guard, no field read, a match on `free` where it stands, a match below a public number, a number as the result, a public pair, and two pairs, each matched (`∃ p₁ p₂ q₁ q₂`, T4).
- **The pair itself in the result.** `match p with | (x, _) => atom!(1 ≤ x) &> p` returns `p`, and the lifter puts the pair of the two field unknowns there. My first version refused it. The scan of section 3 showed the refusal, and `FS.rebuilt` and `FC.rebuilt` now read it.

## 2. An atom over plain numbers (G15.2)

- The atom's operands may be unknowns, public inputs, constants, and successors of these, with no pair among them (Y5). The programs `let a := free; let b := free; atom!(1 ≤ a) &> (a, b)` and `let x := free; let c := 2; atom!(x ≤ c) &> (c, x)` are examples.
- One reader does this (`atom_reader_nums`, `Cleap/Bridge/G15Atom.lean`). It replaces step G14's `guard_numerals`, which was the case with constants only. A guard over constants only is evaluated, and both outcomes are served: `1 ≤ 2 ∧ v = (0, 1)`, and `2 ≤ 1 ∧ …`, which has no results.
- **Independence (Y6).** The same guard alone, beside an unread pair, and beside a matched one has the same graph. `same_graph` proves it.
- **No obligation (Y7).** `#logic_keys` and `#logic_derive_claims` now say that a program without a supply needs no key consistency. Graph then claims and claims then graph both work, for one set of declarations. A second request for the graph is refused, since the graph exists, as for any query.

## 3. The scan of step G14, made again

The scan reads every closed query with a pair result, tests included.

**Served now, ten:**

| Program | Part |
| --- | --- |
| `P11Surface.gB` (returns the pair itself), `P11Surface.gC`, `P11Surface.gSwap`, `V11Tests.j7` | G15.1 |
| `P11Surface.gD`, `P10Tests.pairG3`, `G8Tests.pqNoAt` | G15.2 |
| `G12Table.cPNoneG`, `G14Pairs.ground`, `G14Pairs.mixed` (tests of step G14's refusals) | G15.2 |

**Refused still, and why.** The programs that this step's own tests refuse are left out.

| Reason | Programs |
| --- | --- |
| a real choice before the pair (Y4) | `G10Choice.atomChoice`, `PairEnvGenTests.choiceQ`, `P11Surface.gChoice`, `G12Table.cPChoiceG`, `G14Pairs.before` |
| a second guard | `P11Alias.m6`, `m7`, `m8`, `P11Surface.gEq`, `gEq8` |
| an atom over two pairs (out of scope) | `V14Tests.k3`, `G6Tests.qs`, `G7Tests.twoP` |
| a field that changes with fuel | `G13Source.fuelQ`, `SumToOpen.indepT`, `kxT`, `kFixedT`, `PairEnvGenTests.recQ` |
| a guard inside a field | `P12Tests.t2Call`: matches the pair and posts one atom in each field |
| no pair is left | `G12Table.cPUndefG`, `G14Pairs.gone` |
| the result is the unknown pair, not built or guarded | `AtomSurface.freeP`, `freeNP`, `Admissible.qPair`, `PairTypingTests.pairOut` (these have other routes) |
| one each | `V14Tests.k1` (not a pair of numbers), `V14Tests.k2` (an unknown bound in the result), `G10Choice.altGuard` (a guard in an alternative), `G8Privs.dep` (an operand that depends on another binding, beside a pair's field), `G13Source.posts` (a failure of another form) |

Of the eleven programs that step G14 counted as refused for a choice before the pair, four are served, three are refused for a second guard, one for a guard in a field, and three have a real choice.

**No served program changed its graph** (acceptance criterion 2). Every program that the scan of step G14 accepted is accepted still, and no recorded graph of an earlier step changed. The records that moved are refusals that became graphs, and refusals with new words.

## 4. Refused, each by its own name

An atom over two pairs, one pair read by two names in one atom, a `match` after the guard, a real choice before the match (in the words it had), a pair that fails, a pair with a failing field, a choice of one alternative written by hand, and a failing number or a choice as an operand.

For T3, `match failed with …` and a pair with a failing field that isn't read stay refused; neither gets a graph. For T5, `coin_source` and `coin_program` prove that `(0, 1)` is no result of the source and no answer of the program.

## 5. Deviations and choices

- **D1. Files outside the brief's list.** `Cleap/Bridge/Extract.lean`: the reader of binders asked an unknown for its demand on a match, which it doesn't have. `Cleap/Bridge/GraphTele.lean`: `graphCovers_of_tele_fuel`, where the fuel may differ from the realisation's; the older theorem is a corollary. `Cleap/Meta/Keys.lean`: the sentence of Y7. `Cleap/Bridge/G14Numeral.lean`: the theorem that was generalised. Also the test options' check, row CT2 of `doc/CHECKS.md`, and the older tests whose words moved.
- **D2. `atom!(1 ≤ 2)` doesn't elaborate** with literals alone, since nothing determines the type of the numbers. T7 posts the same atom through `Logic.atom (α := N)`, and through numbers bound by `let`.
- **C1. The evidence that an opening is harmless for a result type** (`SoleChoice`) is a structure passed by name, not a class. An instance for the lifts of numbers and pairs would belong to their owners, and the owner scan says so.
- **C2.** A directly matched `free` has no name in the source, so the long report shows the one that the elaborator made (such as `d_2`).
- **C3.** `#logic_graph_decide` can't decide a point if an unknown is in neither the result nor a bound of the guard. The points of T4 are proved through `graph_iff`.

## 6. Proposals

- **P1. A second guard.** It is now the most frequent refusal of programs that a user would write: `atom!(…) &> atom!(…) &> p`. The guard reader would read a list of atoms.
- **P2. One pair by two names in one atom, and a `match` after the guard.** Both ask for the same thing, that a second name is resolved before an atom or a result is read.
- **P3. An atom over two pairs** (out of scope here). The operand reader has a place for one pair.
- **P4. A constant beside a pair's field in one atom** is refused still, as in step G9.2. The reader of section 2 has the operands; the pair's reader doesn't use it yet.
