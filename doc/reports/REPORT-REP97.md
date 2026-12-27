# Report: step REP97 (a typed world below the root)

27 December 2026 · Claude for Timothy Barbour · Brief [REP97](../TASK-LEAN-AFTER-976.md) (PR 1017) · Base `d4b040b4` (PR 1005), which has [REP77](REPORT-REP77.md) · Lean 4.36.0 · New module `Cleap/Bridge/REP97Move.lean` · Tests `Cleap/Tests/REP97Client.lean` · Trace [REP97](../trace/REP97.md)

## 1. Answer

**Yes, REP77's typed count works at every place.** REP77 calls its unknowns `[0]`, `[1]` and so on, as at the root of the supply. Put the same path `s` behind every name, in the term and in the world. Then the client gives the same result: counts, `exact`, raw flags, nodes and costs, and the same answers with moved names (`count_at`).

* **It holds for more than the fragment.** `count_mv` is for every term over the reference's bits, every world, every fuel and budget, and every injective map of names. The path behind the names is one such map.
* **`countedAt`** is REP77's checked client for a place. **`countedAt_exact`**: if it accepts a list of unknowns and says `exact`, the counts are those of the source. No premise is left.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. How it is proved

1. **Lookups and weights** follow from injectivity alone: an entry of a path, an entry of the world, the type of a place, and the number of assignments of a path (`lookup_mv`, `root_mv`, `typeAt_mv`, `size_mv`).
2. **Bindings are harder**, since they follow equalities between unknowns. Step REP13 proves that for bijections of names. Putting `s` behind a name isn't one, as nothing is moved to the root (`not_onto`).
3. **`extend` closes the gap.** Any injective map agrees with a bijection on finitely many names, and one probe with one path uses finitely many. The bijection is a list of swaps, built one name at a time.
4. **The client** then goes through step by step (`go_mv`).

I considered two other ways. REP13's theorems could be proved again for injective maps, about 150 lines that would repeat it. Or REP77's own proofs could be stated for a place. That is short, but gives only the exact count, not the whole reply, and only for its language.

## 3. The operations for the root alone

| Operation | What it does | Effect |
| --- | --- | --- |
| `Src.lift` in REP77 | calls every guard of `x =:= y` by the root, also if the unknowns are elsewhere | none: no probe reads a guard's name (`lift_probe`, `guard_name`) |
| `world`, `top` and `audit` in REP77 | fix the names `[k]` | `worldAt` and `countedAt` take a place instead |
| `count` in REP69 | starts a program at the root of the supply | a program for a place must drop the place that it gets (`programAt`) |

So nothing stands in the way, and the first operation for the root alone is the guard's name.

## 4. The controls

| Control | REP69's client in that world | The checked client |
| --- | --- | --- |
| Four sources at `[]`, `[1]` and `[3, 1]` | | equal at all three, flags and costs included (`places`) |
| The empty path | | the world is REP77's (`nothing_moves`) |
| Term at `[1]`, world of the root | **exact, 12 and 6**, where 5 and 1 are right | refused: `[0, 1]` is missing (`stale_root`) |
| The root's name beside the moved one | **exact, 30 and 6** | refused: `[0]` is extra, at every budget (`stale_always`) |
| An unrelated unknown `[0, 1]` beside the moved world | **exact, 9 and 2**; 25 and 5 would be right with both | refused (`collision`) |
| An unrelated unknown `[1, 7]` | exact, 25 and 5, right for both | (`no_collision`) |
| A map that gives two unknowns one name | exact, 0 and 2 instead of 2 and 2 | `count_mv` needs its premise (`not_injective`) |

**When do names collide?** Moved names never collide with each other. They collide with an unrelated unknown exactly if it has a moved name (`beside_nodup`). Two sources at different places never do (`places_apart`).

## 5. What is not claimed

* **Generated queries are tested, not proved.** A query of REP76 with two bits, started at three places, gives 1 and 3 in the world for its place. In the world of the root it gives 4 and 8, called exact. That is the trap that REP91 (PR 986) reports. The test is one query at one fuel (`generated`).
* **First unmet obligation:** a proof that a generated query at the place `s` is the query at the root with moved names. For REP76's fragment this needs that matches and `=:=` commute with moves.
* **Calls are out**, as the brief says. A call gets places below its own, so its unknowns have longer paths, and `places_apart` as stated is only for unknowns with one number in front of the place.
* **Integer constraints** are moved by `mvL`, but the client reads them as a cut, as before.
* **Trusted:** Lean's kernel and the meaning of the text in REP77.

I propose no change to the library.

## 6. Checks and reproduction

On the base above, all with success: `lake build --wfail` (2,849 jobs), `lake build --no-build --wfail`, `lake test` (rule R9 checked 88,193 declarations), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `import-bounds.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP97Client
```

The two modules are registered as examples, by their own entry files. They define no `@[logic]` query. No line in `CleapTests.lean`, and no library module, command, setting or CI file changed.
