# Report: step REP10 (may a branch change its map and keep its log?)

24 December 2026 · Claude for Timothy Barbour · Brief [TASK-LEAN-AFTER-476, REP10](../TASK-LEAN-AFTER-476.md) · Trace [`doc/trace/REP10.md`](../trace/REP10.md) · Started from `c524fd6` · Theorems [`REP10Branch`](../../Cleap/Bridge/REP10Branch.lean), [`REP10Exact`](../../Cleap/Bridge/REP10Exact.lean) · Controls [`Cleap/Tests/REP10Branch.lean`](../../Cleap/Tests/REP10Branch.lean)

## 1. Answer

**Yes, if the new map has the same models as the old one on its own, without help from the log.** The log may be reordered, but it must give the same atom at each key. Call this relation `SameBranch`. One step of the real search keeps it, for number terms (`step_same`). So a whole round does as well, with equal flags, refusals and node counts, and corresponding answers in the same order (`replace_branch`).

**Agreement on the joint models of map and log isn't enough.** Take the two branches `x = false` and `x = true`, each with the impossible atom `1 = 0` in its log. Neither has a joint model, so jointly they agree. The guard `x = true` is refused by the first and accepted by the second, and a client can see it in the flags (`empty_refusal`, `empty_seen`).

**No weaker relation will do.** If two branches give every good number term a probe of the same kind, then they are related by `SameBranch` (`sameBranch_iff`). It assumes only well-scoped maps and logs without repeated keys.

The runtime is unchanged, and no change is proposed.

## 2. What one step shows

| Observed, and proved equal | Allowed to differ |
| --- | --- |
| the kind of the probe: value, failure, cut, choice, binding, post, clash | which name of a class of equal unknowns is printed |
| the key and atom of a post or a clash | the first new entry reported with a binding |
| the arities of a choice's alternatives, in order | the order and direction of the map's entries, and its size |
| a refusal, with its key and its reason | the order of the log |
| the children, **in order and with repetitions** | |

Values have the same shape, and their holes are equal in every model (`SameValue.sem`). Both sides use the same names for their unknowns, and the bindings must be well-scoped for each map.

## 3. The two relations

| Statement | Joint models (`SameJoint`) | `SameBranch` |
| --- | --- | --- |
| Definition | the same coherent valuations satisfy the map and the log together | the maps have the same coherent models, and the logs the same atom at each key, each key once |
| Adding shared bindings | both refuse, both succeed and agree, **or one refuses and the other goes on with a branch that has no joint model** (`SameJoint.addBinds`) | both refuse, or both succeed and agree (`SameBranch.addBinds`) |
| When some joint model satisfies the bindings | both succeed (`SameJoint.both_succeed`) | the same |
| Appending a common atom | kept, for any atom and even under different keys (`SameJoint.append`) | kept, for a common key that is new to the log (`SameBranch.append`) |
| A step of the search | not kept | kept (`step_same`) |

`SameBranch` implies `SameJoint` (`SameBranch.joint`). It also gives the same meaning in the sense of the search's own theorems (`SameBranch.holds`).

**An empty model set isn't itself the trouble.** Two branches that have no joint model, but are related by `SameBranch`, have the same outcome at every budget. The trouble is that `addBinds` never reads the log, so a refusal depends on the map's models alone.

**Joint agreement has a second gap: the key.** The same atom under two different keys has the same joint models. A later guard with one of these keys is a post on one side and a clash on the other (`keys_joint`, `keys_seen`).

## 4. The step

`step_same` is about `bdecide`, the function that decides children and refusals in the running search. For branches related by `SameBranch` and a good closed `N.L` term:

1. **Value, failure, cut, clash:** no children on either side, and the same record.
2. **Choice:** one child for each alternative. The k-th child on one side is related to the k-th on the other.
3. **Binding guard:** it holds in both maps, is refused by both, or gives one related child each. Whether bindings *grow* a map decides between the first and the last case. That is a property of the models too: every new entry of a well-scoped map excludes some model (`grow`).
4. **Post:** both open the same fields of pairs and log the atom, or both refuse for one reason (`preparePost_same`).

So each child on one side has exactly one partner on the other. None is lost, added or merged.

**Why the converse holds.** Suppose a model of the first map isn't a model of the second. Then finitely many constructor bindings, read off that model along the paths of one entry, are accepted by the first map and refused by the second (`Accepts.models`). The bindings are good guards, so the search can meet them. For the logs, one atom guard at each key is enough.

## 5. Conditions for repeating the step

1. The two maps are well-scoped and have the same **coherent** models. Agreement on well-typed models only is too weak (section 6).
2. Each log has each key once, and they give the same atom at each key.
3. The term is the same on both sides, closed and good, of type `N.L`.
4. Posts are prepared in the same typing context.
5. Both sides use the same names (section 7).
6. For a round: the waiting branches are related place by place, and budgets and results so far correspond.

**The step gives back conditions 1 and 2 for every child, and the others don't change.** So nothing has to be checked again along the way, and `bbfs_same` is an induction on the budget. Branches needn't be valid or typed, and the atoms' references needn't be reachable. Every valid branch is related to itself (`SameBranch.of_valid`).

## 6. Controls

| Control | Result | Where |
| --- | --- | --- |
| Both directions of an alias | related. The probe prints `y` on one side and `x` on the other, and the two children correspond | `alias_same`, examples |
| Equal marginals, different correlations | not related, not even jointly; the bindings `x = true`, `y = false` separate them | `correlation` |
| Equal maps, different logs | not related jointly | `logs_differ` |
| Equal joint models, different key | related jointly, but not by `SameBranch` | `keys_joint`, `keys_differ` |
| Inconsistent addition | both directions of the alias refuse `x = true`, `y = false`, and both accept `x = y = true` | examples |
| No joint model, one side refuses | a cut is reported on one side only. Both branches are valid | `empty_valid`, `empty_seen` |
| Unexamined sibling | with related heads and unrelated siblings, a budget of 1 shows no difference; a longer round finds two answers against one | `sibling_needed` |
| Private name | section 7 | `hidden_agree`, `collision` |
| A pair opened on one side | the same **well-typed** models, but a choice on the pair is asked on one side and answered on the other | `opened_holds`, `opened_seen` |

## 7. Private names

**Hiding them naively is unsound.** One branch has decided a private unknown `p 2`, and the other a private `p 3`. Seen from outside they agree completely (`hidden_agree`). A client that then binds the name `p 2` is refused by the first and accepted by the second (`collision`). Guard keys collide in the same way.

**A rule to try, not proved here.** Choose a bijection of root names that fixes the visible ones. Ask for `SameBranch` after renaming the first branch's map, log keys and atoms. In addition:

* names that a client introduces later must be fresh for **both** sides;
* **the waiting term must be renamed too.** This search evaluates the whole term again at each node, so the term mentions the names of every unknown the branch has made. A name is private only from what stands outside the search.

## 8. Limits

* **Only `N.L` terms.** Booleans, lists and pairs have their own probes, and I didn't prove the step for them. The relation, the bindings, the posts and the converse's bindings don't depend on the term's type.
* **The check of an answer's log isn't covered.** `searchB` gives a finished branch to the solver, whose columns follow the order of the log and the names of the representatives. The solver has a limited budget, so its labels (dropped, witnessed, unresolved) might differ. They are sound on each side by the theorems that are there.
* **Nothing is claimed about solver completeness, speed or a migration.** A larger or smaller map with the same models may still cost more or less to read.
* **For a real replacement store**, the obligation is now exact: keep the map's coherent models and the log's atom at each key. An implementation that simplifies the map *using* the log, or the log using the map, falls outside this theorem and needs `SameJoint` with a client that doesn't observe when a dead branch is found.

**Difference from the brief:** it asks for a one-step comparison, and I added the round and the converse, since both followed from it. Nothing in the brief was left out. **No decision is needed from Tim.**

## 9. Trusted inputs and checks

Trusted: Lean's kernel. Sections 3 to 5 are quantified proofs. The controls are finite examples that the kernel evaluates, apart from `hidden_agree` and `opened_holds`, which hold for all valuations. Nothing is measured or estimated. Axioms are at most `propext` and `Quot.sound`, pinned in the tests.

Lean 4.36.0, four cores, 24 December, on `c524fd6` plus this step.

| Command | Outcome |
| --- | --- |
| `lake build --wfail` | passed, 1920 jobs |
| `lake test` | passed: 38,111 declarations, no violations; the two uses of `Classical.choice` are those already on the exception list |
| `lake exe coverage` | passed: 37,527 pairs in 794 modules |
| `lake exe inventory` | passed: 855 modules, no excepted edge |
| `check-owner-imports`, `check-source-deps`, `check-forbidden`, `check-guard-order`, `check-classical`, `check-compat`, `check-trace` in `scripts/` | passed |
| `python3 scripts/import-bounds.py`, `python3 scripts/gen-e3-company.py --check` | passed |
| `scripts/test-checks.sh a`, `b`, `c` | passed, all 28 files |

Left to CI: the self-tests of the integration scripts and `mypy`. This step doesn't change those scripts.
