# Report: step REP4 (when may a store change its representation?)

24 December 2026 · Claude for Timothy Barbour · Brief [TASK-REP4](../TASK-REP4.md), [assignment](../TASK-LEAN-AFTER-451.md#rep4) · Trace [`doc/trace/REP4.md`](../trace/REP4.md) · Started from `e9da3fd6` · Model [`Cleap/Bridge/REP4Store.lean`](../../Cleap/Bridge/REP4Store.lean) · Tests [`REP4Store`](../../Cleap/Tests/REP4Store.lean), [`REP4Map`](../../Cleap/Tests/REP4Map.lean) · Costs [`scripts/rep4`](../../scripts/rep4)

## 1. Answer

**A client can't notice a change of representation if corresponding updates keep all lookups equal.** That condition is sufficient, and it is also necessary (`run_agree`, `closed_iff`). Then every client returns the same value, makes the same reads in the same order, and ends in states that agree. The three laws about lookup are a convenient way to get the condition.

**The first operation that breaks it is one that looks behind the live binding.** `[(x,1)]` and `[(x,1),(x,7)]` agree for every client of `empty`, `lookup` and `update`. Removing the first binding exposes 7 in one and nothing in the other, and no operation on tables can do that for every list (`no_table_pop`).

**Recommendation: use the relation, and add a normal form only where states are compared, printed or read many times after many overwritings.** If only the shadows are a cost, delete the old binding at each write. That needs no list of keys.

**For the search's own decision map, neither the relation by raw lookups nor the values of single unknowns is right.** Section 5 has the relation that its `addBinds` does keep: the same coherent models. No production change follows from this step.

## 2. The interface and the theorem

A `Store` has states, `empty`, `lookup` and `update`. A `Client` returns a value, looks a key up and goes on, or writes and goes on. **A legal continuation is any total function from the answer, a value or its absence, to the rest of the client.** The type of clients names no state, so a client can't look at one.

| Statement | Needs | Theorem |
| --- | --- | --- |
| Related states give the same run | updates keep agreement (`Closed`) | `run_agree` |
| `Closed` is necessary as well | nothing | `closed_iff` |
| One lookup at each key determines agreement | nothing | `agree_of_lookups` |
| Agreement is what clients see | `Closed` | `agree_iff` |
| `Closed` for two stores | the laws `same` and `others` of both, and decidable equality of keys | `Lawful.closed` |
| Agreement at the start | the law `empties` of both | `Lawful.agree_empty` |

**Which laws enter.** The induction uses none of them. `same` and `others` are used once, to show `Closed`. `empties` is used only when both runs start from empty. `Agree` is defined by lookups and not by clients, so the converse isn't circular.

**Agreement isn't correctness.** Two copies of the faulty store that appends simulate each other, though the law `same` fails (`appending_closed`). The theorem compares two stores. Only the laws say that either one is a store.

**Clients.** The theorem is applied to `bump` (read, change, read again, with a branch on presence) and `twice` (two updates and a read, all keys arbitrary). Each use is one line. What they return follows from the laws (`bump_value`, `twice_value`), for coincident keys too. `adaptive` writes twice to one key, over a shadow that is there already, and a read decides which key is written next. Lists and tables make the same reads, while the raw list has grown to five bindings of that key.

## 3. Conversions, and where the enumeration enters

| Fact | Equality | Enumeration | Theorem |
| --- | --- | --- | --- |
| Every list agrees with its table | lookups | no | `toTable_agree` |
| Only one map keeps the lookups | pointwise | no | `toTable_unique` |
| Only one map keeps `empty` and `update`, into any lawful store | lookups | no | `replay_unique` |
| Lists without shadows that agree are rearrangements of each other | permutation | no | `perm_of_agree` |
| Table to list to table | lookups | complete | `expand_agree` |
| List to table to list | lookups | complete | `normal_agree` |
| Equal lookups if and only if equal normal forms; idempotent | **equal lists** | complete, and the same one on both sides | `normal_iff`, `normal_idempotent` |
| A normal form has no shadow | | without duplicates | `normal_distinct` |
| A list whose keys stand in the enumeration's order is its own normal form | **equal lists** | without duplicates | `normal_fixes` |

**The enumeration first enters at `expand`,** which has to list a function. Nothing about clients needs it. By `perm_of_agree` it isn't needed to remove shadows either: it only fixes an order.

**Reversing the enumeration.** The raw normal forms can differ (`orders_differ`). They still agree at every key, are rearrangements of each other, have the same length, and give every client the same run (`normal_order`, `orders_unseen`). What is lost is equality of lists, and with it any observer of the order, such as the first binding.

**No inverse.** With one key and one value, no map sends every table back to the list it came from (`no_raw_inverse`). Here this uses extensionality of functions, which Lean has. For maps that treat pointwise equal tables alike it doesn't (`no_raw_inverse_pointwise`).

**Two proofs of one client statement.** `client_direct` is one simulation. `client_by_table` uses that agreeing lists have *equal* tables, but it must still relate each list to its table by the same simulation. So for clients the second route saves nothing. **Uniqueness saves proofs in two other places.** Any function of a normal form, even one that reads its length or order, gives equal results with no proof about that function (`observer_of_normal`). And two independently written conversions that keep the operations agree with no proof that compares them (`replay_unique`).

I didn't build the quotient. The brief allows either route, and CA9B found that it gave clients nothing more.

## 4. Controls

| Control | Result | Where |
| --- | --- | --- |
| Shadow | no client separates the two lists; their lengths differ | `shadow_unseen` |
| Observer of the raw history | all values of a key, `[1]` against `[1, 7]`. Lookup is its first element | `history`, `find_head` |
| Update that appends | fails read-after-write at a live key, and passes at every absent one | `appending_wrong`, `appending_absent` |
| Pop | 7 against nothing; not an operation on tables | `no_table_pop` |
| Delete every binding of a key | is an operation on tables | `deleteAll_table` |
| Order | section 3 | `orders_differ`, `orders_unseen` |
| Edge cases | twelve clients on five stores against answers written by hand. The appending store fails exactly the five that overwrite a key with another value | `cases`, `passes` |
| Two branches of a search from one state | agreement carries over to both. A store that leaks the first branch's writes passes as a single history and fails here | `fork_agree`, `leaky` |

## 5. The real decision map

The two Agda reviews asked for a look at reachable maps. `REP4Map` reads `KicsLean.DecisionMap` and changes nothing.

* **Reachable maps have no shadowed entries, and this now holds for `addBinds` alone.** From a map with one entry for each key, adding *any* bindings gives such a map (`addBinds_nodup`). The other producers had this already: a node's children (`Grows.nodup`), an answer with a derivation, and every branch that the constraint search reaches (`bbfs_valid`).
* **Under that premise raw lookups determine everything the map computes.** Two such maps with equal lookups are rearrangements of each other, by the model's `perm_of_agree`. So `hasAlias`, `canon`, `decision` and `occurs` are equal, and `addBinds` keeps the relation (`SameEntries`).
* **Without the premise they don't.** `hasAlias` sees a shadowed alias. The fuel of `canon` counts shadowed entries, which shows on a cyclic map. `addBind` makes neither.

| Relation between maps | Judgement | Evidence |
| --- | --- | --- |
| Equal raw lookups | **too fine**: `i := j` and `j := i` differ, and have the same models | `directions_differ`, `directions_models` |
| Each unknown may take the same values by itself | **too coarse**: with and without `i = j` they agree, and one more binding separates them | `alone_agree`, `alone_lost` |
| The same coherent models | kept by `addBinds`: both sides refuse, or both succeed with the same models | `SameModels.addBinds` |
| The same map, for a branch with constraints | **too coarse**: the atoms are in the log | `log_unseen` |

`SameModels` assumes well-scoped maps and bindings that are well-scoped for each, as the search's are.

**What a study of a real constraint store must observe in addition:**

1. the joint models of the map **and the log**, for all visible unknowns together;
2. aliases up to direction. A client that prints representatives sees the direction, so either forbid that or rename consistently;
3. private unknowns hidden, up to renaming, without clashes;
4. a cut as an answer of its own;
5. successor states for each branch of a search, not for one history;
6. order of answers and node counts, if clients may see them. Nothing here is about a whole search or a probe.

## 6. Costs

Milliseconds, median and range of five interleaved runs, compiled, on a shared cloud machine with four cores. The program stops if the stores disagree on the sum of the reads. Each input has 8000 reads.

| Input | Store | Writes | Reads |
| --- | --- | --- | --- |
| Short: 8 keys, 8 writes | `lists` | under 0.005 | 0.21 (0.19–0.30) |
| | `tables` | under 0.005 | 0.45 (0.42–0.50) |
| | `tidy` | under 0.005 | 0.20 (0.18–0.25) |
| | `normals` | 0.005 (0.005–0.007) | 0.20 (0.18–0.21) |
| Shadow-heavy: 8 keys, 8000 writes | `lists` | 0.09 (0.09–0.20) | **161** (131–210) |
| | `tables` | 0.16 (0.14–0.54) | **375** (310–441) |
| | `tidy` | 0.32 (0.23–0.52) | 0.13 (0.13–0.18) |
| | `normals` | 2.6 (2.2–3.5) | 0.13 (0.11–0.19) |
| 1000 keys, each written once | `lists` | 0.02 (0.01–0.02) | 14 (12–16) |
| | `tables` | 0.02 (0.01–0.03) | 25 (21–29) |
| | `tidy` | 2.2 (2.2–2.6) | 12 (9–17) |
| | `normals` | **905** (827–1047) | 13 (8–17) |

`tidy` deletes the old bindings of a key when it is written. `normals` normalises after each update.

| One conversion | Short | Shadow-heavy | 1000 keys |
| --- | --- | --- | --- |
| Raw list to normal form | 0.001 | 0.19 (0.14–0.22) | 1.4 (1.1–1.9) |
| Table to list | 0.001 | 0.39 (0.30–0.52) | 3.1 (2.3–4.3) |

* **Normalising once pays quickly on a list full of shadows.** It costs 0.19 ms here, and an average read of the raw list costs 0.02 ms, so about ten reads earn it back.
* **Normalising after each update doesn't pay.** With 1000 keys it costs about 400 times what deleting on write costs, and the reads are no faster.
* **A table as a function is a list in disguise.** Each update wraps it once more. It was about twice as slow as the list, as CA9B found in Agda.

The ratios are for these inputs, in which one key is overwritten all the time and all keys are read in turn.

## 7. Compared with CA9B

The relation, the three laws and the induction are the same, and the proofs were done again independently in Lean. New here:

* `Closed` is the exact premise of the client theorem, and the laws are one way to it. CA9B's theorem assumes the laws.
* The order of the reads is part of the statement.
* Maps that keep the *updates* are unique, not only maps that keep the lookups.
* Shadow-free lists that agree are permutations of each other, with no enumeration.
* The section on the real decision map.

CA9B has more on histories, permutations of raw lists and the quotient.

## 8. Is either organisation worth using in CLeaP?

**The relation: yes, as a local pattern.** Name the observations, prove that each operation keeps them, and do one induction over clients. `SameModels.addBinds` is that pattern for the real map, and it followed from theorems that were there. No shared interface or typeclass is proposed.

**Normal forms: not now.** The decision map can't gain from removing shadows, since it has none. A canonical order of entries might matter if maps were compared for equality often. Today `sameAs` compares them as sets, and I didn't measure whether that costs anything.

**No decision is needed from Tim.**

## 9. Trusted inputs and checks

Trusted: Lean's kernel, and for section 6 the compiler and the clock. The model imports nothing. Axioms are at most `propext` and `Quot.sound`, and the client theorem, `closed_iff` and `replay_unique` use none. The tests pin this.

Lean 4.36.0, four cores, 24 December, on `e9da3fd6` plus this step.

| Command | Outcome |
| --- | --- |
| `lake build --wfail` | passed, 1854 jobs |
| `lake test` | passed: 36,790 declarations, no violations; the two uses of `Classical.choice` are those already on the exception list |
| `lake exe coverage` | passed: 36,416 pairs in 761 modules |
| `lake exe inventory` | passed: 822 modules, no excepted edge |
| `check-owner-imports`, `check-source-deps`, `check-forbidden`, `check-guard-order`, `check-classical`, `check-compat`, `check-trace` in `scripts/` | passed |
| `python3 scripts/gen-e3-company.py --check` | passed |
| `scripts/test-checks.sh a`, `b`, `c` | passed, all 28 files. Three were run one by one after the generated import list was written again, and two after a missing `zstd` was installed |
| `cd scripts/rep4 && lake build && .lake/build/bin/rep4` | section 6, eight seconds; not in CI |

Left to CI: the self-tests of the integration scripts and `mypy`. This step doesn't change those scripts.
