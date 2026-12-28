# Report: step REP121 (one extra list left in a six-field face)

27 December 2026 · Claude for Timothy Barbour · Brief REP121 in `doc/TASK-LEAN-AFTER-1147.md` (PR 1201) · Base `c83c77bf0f22cf74d336ca4a190f4e0d0ecce601` (`main` with #1236) · Lean 4.36.0 · New modules `Cleap/Bridge/REP121{Order,Near}.lean` · Tests `Cleap/Tests/REP121{One,Two,Three,Single}.lean` · Scripts `scripts/rep121/{certificate.rs,places.py}` · Trace [REP121](../trace/REP121.md)

## 1. Answer

**An absent list of four fields has almost no choice.** Take a table for six fields or more that has the empty tail and one extra list `q`, which is absent and has four fields. The pairs of the table put the fields in an order (step REP118). Then **the four fields of `q` are neighbours in this order, and `q` has them backwards** (`four_near`). For six fields that leaves 3 of 360 lists, and each of these three is possible (`exactly`).

**For seven fields and two extra lists** `p` and `q`, where `q` has four fields: leave out a field `a` that only `p` has. Then `q` is the only extra list, so its fields are neighbours but for `a` (`face_near`). If `p` has two such fields, they are neighbours without exception (`seven_near`). `final_near` says this for the tables of step REP117. Six of its seven sizes have such a `q`.

Nothing is assumed about names or directions. The bounds stay at 6,398 and 6,433 orders.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The equations

Without the field `a`, the tails are a table for the other six, and the surplus is `q` alone (`one_face`). So each demand has one tail, but the six demands of `q` have two. The empty tail stays.

**This isn't step REP111's case.** There the empty list was one of the two extra lists. A face without a field of the other list then has the empty list as its only extra one, and step REP111 takes the empty tail out. Here the empty tail is there, and the absent list has four fields or more. Neither step uses the other.

**Lengths.** By step REP95 the list has four, five or six fields. **The counts of step REP93 don't restrict the place.** They say that the number of tails with exactly the fields of `S` depends only on the size of `S`, and that there is one more for the fields of `q`. So they are equal for all 360 lists. The orders of the tails decide.

## 3. The classification

Fields are named by their places, so all pairs run forwards.

| Fields of `q` | Lists | Possible | Which | Status |
| --- | --- | --- | --- | --- |
| 4 | 360 | 3 | `3210` `4321` `5432` | proved, in both directions |
| 5 | 720 | 14 | `01435` `02134` `02145` `02453` `12435` `20135` `32501` `34012` `34501` `34512` `43210` `45012` `45032` `54321` | these are possible in Lean (`others`); that no other is, is the solver's answer |
| 6 | 720 | 21 | `012345` `012534` `102354` `103254` `105234` `120345` `123054` `125034` `204153` `210543` `304152` `324150` `325410` `452301` `453201` `504132` `513240` `524130` `534120` `541032` `543210` | tables from the solver, counted again by the script; the rest is the solver's answer |

## 4. The proof for four fields

* **The form** (`Ranked`, `ranked_of`). The fields get their places as names. The empty tail, the 15 pairs and 20 tails with three fields backwards are known.
* **The mirror image** (`Ranked.mirror`). 190 of the 357 lists are enough.
* **The search** is step REP110's (`Pairs.closed_sound`). For each list all ways to serve its six demands twice are tried, first the demands of its own fields. 111 lists have no such way at all. The others have 6,516 together, with a certificate each. These have 73,595 steps. A poor certificate makes the check fail and can't lose a table.
* **`all_lists`**: no list is forgotten.
* **More than six fields** (`four_near`): the four fields of `q`, any other field `z` and one more give six. So `z` is before all fields of `q` or after all of them.

The kernel takes three to four minutes for each of the three modules with certificates. They are built at the same time.

## 5. What this could mean for seven fields

This section is **evidence from a solver and no theorem**. If `p` and `q` are the extra lists of a table with 1,959 tails, then without a field that only `p` has, `q` must be in the table of section 3, and the other way round. Up to names, exchange and direction this leaves 310 pairs.

| Fields of `p` | Of `q` | Common | Pairs left | With a table |
| --- | --- | --- | --- | --- |
| 4 | 4 | 1 | 1 | 0 |
| 4 | 4 | 2 | 1 | 0 |
| 4 | 4 | 3 | 16 | 0 |
| 5 | 4 | 2 | 15 | 0 |
| 5 | 4 | 3 | 60 | 0 |
| 5 | 5 | 3 | 49 | 0 |
| 6 | 4 | 3 | 168 | 0 |

**The solver finds no table for any of them.** It needs a second or two for each. So 1,959 tails seem to be impossible, and seven fields would need 6,399 orders at least. As a control, the same program finds step REP112's six-field table with two absent lists. No exclusion follows from this until Lean has it.

## 6. Controls

* `needs_absent`: if `q` is a tail, it needn't have its fields backwards. The example is `0 1 2 3`.
* `five_apart`: with five fields in the table, `0 1 3 4` can be the absent list. So six are needed.
* `lost`, `other_list`: a certificate without its last step, and the certificates of another list, are refused.
* `places.py` is written from the definitions. It agrees with Lean about the lists of four fields, and about the nine tables.

## 7. What is left

* **The 310 pairs in Lean.** For the first two sizes `four_near` alone leaves one pair each. The sizes with five and six fields in `p` need the second and third row of section 3, or a direct search with `q` fixed.
* A proof of the rows for five and six fields, by the same search.

## 8. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP121Single                          # four to five minutes
rustc -O -o /tmp/certificate121 scripts/rep121/certificate.rs
/tmp/certificate121 1                                        # the certificates again; also: 2, 3
python3 scripts/rep121/places.py --seven                     # some minutes; needs python-sat
```

**Shared files changed:** none. No declaration is generated. No production, CI, command or policy change.
