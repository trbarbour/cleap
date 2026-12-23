# Report: step C5 (what a count counts)

23 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-C5.md` · New module `KicsLean/CountDerivations.lean`, with the public statements in `KicsLean/CapsuleCount.lean` · Tests `Cleap/Tests/CountDerivations.lean` · Trace `doc/trace/C5.md`

## 1. Answer

**A count is right: it is the number of derivations of the value, each counted once.** This is now a theorem, for every program, and no counterexample was found. C5.1 to C5.4 are complete and T1 to T4 pass. `Search.lean` and `Capsule.lean` are unchanged, and so is every answer.

| Part | What is proved | Theorem |
| --- | --- | --- |
| C5.1 | Any two answers of a round give different alternatives to a choice that was open where their paths parted | `searchAt_differ` |
| C5.2 | If the node budget sufficed, the answers of a round are all its derivations, each once | `searchAt_enumerates` |
| K4 | In a round that was cut, each answer has a derivation, and no two the same | `searchAt_derives`, `searchAt_differ` |
| C5.3 | The count of `v` in a decided counted capsule is the number of derivations of `v`; the size is the number of all derivations | `capsuleCounted_count_derivations`, `capsuleCounted_size_derivations` |

Axioms: `propext` and `Quot.sound`, pinned in the three files. The list of derivations, `derivationsOf`, uses none.

"Derivation" means one of the **target**: a node of the search tree where the compiled program has a value. Whether that is what a user means by a way to get a value is Q22 (section 5).

## 2. The hypotheses that were needed

**Nothing is asked of the program**: it needn't be good, well-scoped or free of variables. What is asked is a law of the type, `OpenSteps`: a probe stops only at a choice that is open, and a guard only adds entries for open IDs. It holds for every term and map of `N.L`, `Bool.L`, `List.L` and `Pair.L`. A generated type that is connected to one of these has it by one line, `Transport.openSteps`.

- **The law can't be dropped.** `Forgetful` (T3) is a type whose probe forgets what was decided. Its search reports one map twice.
- **The search over rounds also needs `LawfulProbe`**, which stability across fuel already needed. The search keeps answers from earlier rounds that were cut. They are derivations of the last round because a program refines with fuel.
- **C5.2 needs less than an exhaustive round**, namely that the node budget sufficed. If the fuel was cut, the answers are still all derivations of the tree at that fuel.

## 3. Where this differs from the brief

- **K2 expected that a choice whose list repeats a number breaks the claim. It doesn't.** The list holds the arities of the alternatives, and `[0, 0]` is the usual case. The search numbers alternatives by their position, so two of them never get the same number (`branchMaps_differ`; `t3_repeated` has three equal arities and three derivations). The counterexample for T3 is therefore a type, not a program.
- **K1's invariant is stronger than "the maps are different lists", and has to be.** The search over rounds compares maps as sets of entries (`sameAs`). If two derivations could have the same set, it would drop one, and the count would be too low. Maps that differ at a choice are never `sameAs` (`Differ.not_sameAs`).
- **K3: I chose the list.** `Enumerates p l` says that no map occurs twice in `l` and that its members are the answers with `p`. The list is itself the correspondence as data. Any two such lists have the same length, so C5.3 holds for whichever list a client has.
- **A derivation is given by its map and value.** Its depth is determined by them (`Derivation.unique`).
- **The statements about the capsule are in `CapsuleCount.lean`**, not in the new module. The audit of the count gate allows no other file to mention a gate, and it reported them where I had put them first. The new module proves the same about the list of ground answers. So `CapsuleCount.lean` imports it, and the generator's imports hold one module more (159, pinned in `PairRouteClient.lean`). It takes about two seconds to build.
- **The tests import `Cleap.Tests.CapsuleCount`** for the five programs and their gates, as three other modules do.

## 4. What the theorem doesn't say

**It doesn't say that separate choices of the source get separate IDs.** `t3_collided` gives two coins one ID by hand. The target then has two derivations where the source has four, and the count is two. The search is right and the program is wrong. The Agda study found the same limit (`collision` in `doc/reports/REPORT-CA2.md`, section 3). For generated programs it rests on how the generator splits supplies.

It also says nothing of counts with unknowns or constraints, or of the order of answers.

## 5. A note on Q22: what a derivation of the source could be

**Candidate.** CA2's judgement `ρ ⊢ e ⇓ (Δ , p)` (`agda/src/Meaning/Demand.agda`): the expression `e` yields the part `p` of a value and demands exactly `Δ` of its bindings. A binding is skipped or evaluated once, every use reads the same result, and the uses together must demand exactly what was supplied. The count of `v` would be the number of derivations of `e yields v`. It fits Astra's proposal for Q22: only demanded choices count, with the alternative taken, and a shared demand counts once.

| Program | Derivations of the target (T2, by the theorem) | CA2's bag | Why |
| --- | --- | --- | --- |
| `zero` | 1 | 1 | no choice |
| `zero <\|> zero` | 2 | 2 | equal values, different alternatives |
| `let x := coin; zero` | 1 | 1 | the choice is never demanded |
| `let x := coin; (x,x)` | 2 | 2 | one choice, read twice |
| `(coin,coin)` | 4 | 4 | two choices |

The third column is taken from Q22 in `doc/DESIGN.md`, which records that CA2 gives the same five. Nothing was run in Agda in this step.

**Two questions stay with CA4.** I read them from section 3 of the review (`doc/REVIEW-CA2.md`):

1. **Does the judgement count only choices?** Its derivations also hold evidence of how much is demanded. For a fixed input, observation and choice of alternatives, that evidence should be unique. If one part of a value could be demanded in two ways, a program without any choice would count 2. `results≅` can't show this, since both of its sides would count the same two.
2. **Does translation keep the derivations?** For each closed expression and value, the derivations of `e yields v` should correspond one to one with those of the generated tree. This needs the invariant that inherited choices and newly allocated ones have different identities, which is the limit of section 4.

With both answered, C5.3 would join them to a count that a user can read off the source, for that language. Lean's surface language would need its own version of the judgement.

## 6. Proposals

| # | Proposal |
| --- | --- |
| P1 | In D24 and Q22, replace "no theorem says that their decision maps differ or that they correspond one to one with derivations" by the theorem, and keep the limit of section 4 beside it. |
| P2 | Let the owner of a lifted type provide its `OpenSteps` instance, with a row in the owners' contract. Today a client of a generated type writes one line, as it does for reading ground values. This touches `Cleap/Std`, so it was left out here. |
