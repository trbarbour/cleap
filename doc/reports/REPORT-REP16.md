# Report: step REP16 (how small can the constructor-demand basis be for a nested product?)

24 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-LEAN-PARALLEL-501.md`, REP16 · Started from `fc30442` · New module `Cleap/Bridge/REP16Nested.lean` · Tests `Cleap/Tests/REP16Needed.lean`, `REP16Cases.lean` · Enumerator `scripts/rep16/enumerate.lean` · Trace `doc/trace/REP16.md`

## 1. Answer

**For a bit beside a pair of bits, 23 tests decide every client, and none of the 23 can be left out.** Step REP9 had 325 sequences of demands, and 65 after the outer constructor was deleted. Each test shares the value and demands some of its positions in a given order.

A constructor in a sequence can be deleted in two cases. Let `p` be the constructor and `q` something inside it, at any depth:

| Case | Theorem | Why |
| --- | --- | --- |
| `p` is demanded after `q`, anywhere later | `asked_early` | the constructor is known by then, so the demand makes no choice and can't wait |
| `p` is demanded immediately before `q` | `asked_late` | the demand of `q` begins with the demand of `p`, so nothing is observed between the two |

**If something outside `p` stands between `p` and `q`, the deletion fails** (`gap_fails`). A sequence in which neither case applies is called tight. **`tight_iff` holds for every type of nested pairs:** two closed programs agree under every client if and only if they agree under the tight sequences.

| Type | All sequences | Without the outer constructor | Tight | Needed |
| --- | --- | --- | --- | --- |
| a pair of bits | 15 | 5 | 5 | all 5, REP9 |
| **a bit beside a pair of bits** | 325 | 65 | **23** | **all 23, proved here** |
| a pair beside a pair | 13,699 | 1,957 | 225 | open |
| one level deeper: `bit × (bit × (bit × bit))` | 13,699 | 1,957 | 137 | open |

**What "needed" means.** Leave out any one of the 23, and two programs agree in the other 22 and differ in that one (`needed`). So no proper part of these 23 is enough (`no_part`). It is not a claim about other families of clients. A client with choices of its own can first choose which test to run, so one client could stand for several tests. That is an argument and not a theorem here.

**Axioms.** `propext` and `Quot.sound`, pinned for the headline theorems.

## 2. The 23 tests

`B` is the first bit, `C` the inner constructor, `X` and `Y` its bits, and `O` the outer constructor.

| Group | Tests | Number |
| --- | --- | --- |
| The outer constructor alone | `O` | 1 |
| The three bits, in every order, stopping anywhere | `B`, `X`, `Y`, `BX`, `XB`, `BY`, `YB`, `XY`, `YX`, `BXY`, `BYX`, `XBY`, `XYB`, `YBX`, `YXB` | 15 |
| `C` where a client stops at it | `C`, `BC` | 2 |
| `C` with `B` between it and what follows | `CB`, `CBX`, `CBY`, `CBXY`, `CBYX` | 5 |

`sequences` is this list and `number` the three counts, both checked by the kernel.

## 3. Reconstruction

Both deletion theorems have one form. For every closed program and every list of alternatives:

```text
what (g ++ p :: g') sees  =  mapOut (put g.length) (what (g ++ g') sees)
```

`put n` writes the constructor's `false` after the first `n` bits. `mapOut` changes only the bits. So the events with their places, the alternatives left, and the place at which the client waits are the same for both clients. No other observation is needed.

**When neither case applies, the state after `p` is needed.** A client that waits in a prefix is a client that waits at the same place in the longer sequence (`asked_waits`). The observation that shows it is the test that stops at `p`. In `C, B, X` that prefix is `C`. The test `CBX` is needed as well as `C`, `CB` and `BX` (row `CBX` of section 5).

**Both directions.** Every sequence without repetitions is tight, or has a constructor that can be deleted (`loose_of_tightFrom`). The deletion leaves a shorter one that isn't empty. Induction on the length gives sufficiency. Necessity of the whole family is immediate, because the tests are clients.

**How the proof goes below the outer pair.** `Reads` says that to demand something inside a field is to read the field and then to demand from what was read. The reading is settled once it is done. So the statement for the outer constructor, which REP9 has, passes to every depth by induction on the position.

## 4. The deletion that fails, and the cases of the brief

`Cleap/Tests/REP16Cases.lean`. `coin n` is `false <|> true` at the place `n`.

**The failed deletion** (`gap_fails`), with the test `CBX`:

```text
unused      =  (coin 1, (coin 2, false))
unusedPair  =  (coin 1, (false, false) <|> (true, false))      -- the choice at the place 2
```

| Test | `unused` | `unusedPair` |
| --- | --- | --- |
| `BX` | the same | the same |
| `CBX` with no alternatives | waits at 1 | waits at 2 |
| `CBX` with `true, false` | events `1 true`, `2 false` | events `2 true`, `1 false` |
| `C` with `true, false` | `true, false` left | event `2 true`, `false` left |

The other cases compare full outcomes, and each table says for all 23 tests whether they tell the programs apart:

| Case | Programs | Tests that tell |
| --- | --- | --- |
| A field that nothing uses | the two above | the 7 with `C`; `Y`, `BY`, `YB`, `YBX` (`unused_table`) |
| Independent siblings | `(coin 1, (coin 2, coin 3))`, and the same with coin 2 tossed by the inner constructor | the 7 with `C`; those with `Y` that don't have `X` before it (`siblings_table`) |
| A shared coin | one coin for all three bits, and one for `B` with another for `X` and `Y`, all at one place | the 14 that demand `B` and an inner bit (`shared_table`) |
| Distinct coins at one place | `X` and `Y` share a coin, or have one each | the 10 that demand both (`inside_table`) |
| The same coins with names or without | `(coin, (coin, coin))` and `let p, q, r := coin; (p, (q, r))` | none, so no client does, by `tight_iff` (`distinct_named`) |
| A client's own choice between `C` and `X` | `unused` and `unusedPair` | the client tells them apart, by the order of the events (`own_choice`) |

**The last row explains why `C` alone must stay.** The test `C, X` can't tell the two programs apart, so `C` is deleted there. A client that makes a choice of its own between the two demands can. Agreement on `C` alone, with the rest, decides that client too.

## 5. Each of the 23 is needed

`Cleap/Tests/REP16Needed.lean` has a row for each test: two programs and the number of coins that they can toss. The kernel checks that they differ in the row's test and agree in the other 22, over all lists of alternatives up to that length, at which all runs end (`rows_checked`). `agree_of_passes` extends this to every list.

All are programs of step C6 of the form `(b, c; (x, y))` with shared coins at one place, so an event doesn't say which coin was tossed. Three ideas give all rows:

| Rows | Idea |
| --- | --- |
| `O` and the four single positions | one coin is tossed at this position or not, and everything else tosses it too |
| The eight with two demands | the first demand tosses `q` and `r` in one order or the other. The second tosses `p` only if `q` is `false`. A third would toss `p` anyway |
| The ten with three or four demands | the demands toss `p, q, r` in orders that match for all sequences but the row's. The last demand looks at which coin was `true`. In `CBX` and `CBY` it tosses one more coin or not. In `BXY`, `BYX`, `CBXY` and `CBYX` it returns one of two further coins, and the demand before it has tossed one of them |

**How they were found.** A search over fixed orders of coins found most rows, and found none for `BXY`, `BYX`, `CBXY` and `CBYX` in about 10⁸ samples each. That was not evidence that the four could be left out. They came from putting two smaller pairs of programs together: one that only the prefix tells apart, and REP9's pair that only one order of two bits tells apart.

**Fast checks.** Running the clients in the kernel took over four minutes for five of the rows. By `asked_iff`, what a client sees is decided by the readings of the program's lifted value, and all 23 rows then take 20 seconds.

## 6. The enumerator

`lake env lean --run scripts/rep16/enumerate.lean` lists the tight sequences of seven types, and compares them with `tightSeqs` up to seven positions. Then it searches for counterexamples with the evaluator alone, without the theorem.

| Search | Outcome |
| --- | --- |
| All programs up to 9 nodes, coins at one place | 15,711 |
| Classes under the 23 tests | 496 |
| Programs compared with an equal one in the other 302 tests | 15,215 |
| **Counterexamples** | **0** |

It takes 12 minutes. With the argument `7` it takes 30 seconds, for 687 programs.

**The smallest terms for a deletion that fails.** Programs are ordered by nodes. For each test with `C`, the script finds the first program for which an earlier one agrees without `C` and differs with it. So the larger of the two is as small as possible within the sample.

| `C` is left out of | Smallest pair | Nodes |
| --- | --- | --- |
| `BC`, `CB` | `(false, (false, false))` and `(false, (false, false) <\|> (false, false))` | 5 and 9 |
| `CBX` | `(coin, (drop coin, false))` and `(coin, (false, false) <\|> (false, false))` | 8 and 9 |
| `CBY`, `CBXY`, `CBYX` | the same with the first two inner bits exchanged | 8 and 9 |

`drop coin` is `if coin then false else false`. The pair of section 4 has 5 and 9 nodes and two places. In this grammar the larger program can't have fewer than 9 nodes, at any places: the inner constructor makes a choice only if two pairs stand under it.

These are finite trials. Sufficiency rests on `tight_iff`, and necessity on `needed`.

## 7. The next depth

`tight_iff` covers every depth, so these numbers are enough:

| Type | Positions | Tight sequences |
| --- | --- | --- |
| `(bit × bit) × (bit × bit)` | 7 | 225 |
| `bit × (bit × (bit × bit))` | 7 | 137 |
| `(bit × bit) × (bit × (bit × bit))` | 9 | 2,491 of 986,409 |
| `bit × (bit × (bit × (bit × bit)))` | 9 | 1,077 of 986,409 |

**Conjecture.** At every type of nested pairs each tight sequence is needed: two programs differ in it and agree in all other tight ones. It is proved for a bit, for a pair of bits (REP9's five tests) and for a bit beside a pair. For the next depth it says that none of the 225 or the 137 can be left out. The construction of section 5 suggests a proof by induction on the sequence, which I haven't tried.

## 8. What isn't proved

* The conjecture above, and any statement about the smallest number of clients of other kinds.
* Anything about generated matches, which belong to step REP17, and about unknowns, recursion, failure, or types with several constructors.
* The theorem compares closed programs that are named, shared or run at each use. It doesn't put a program in place under other bindings.

**Differences from the brief.** The deletions and the reduced family are proved for every type and not only for a bit beside a pair. The reduction to 65 isn't used in the proof, since the outer constructor is a case of the same two deletions.

## 9. Acceptance

| Item | Declaration or test | Trusted besides the kernel |
| --- | --- | --- |
| 1. 325 to 65, two deletion rules, the prefix observation | `number`; `asked_early`, `asked_late`; `asked_waits`, `gap_fails` | nothing more |
| 2. Cases, with full outcomes | the tables of section 4 | the places written in the examples |
| 3. Reconstruction, both directions | `Loose.asked`, `tight_iff`, `tightTests_iff` | `soutcome` as what a client may see, `seval` as the meaning of the language |
| 3. A failed deletion with its terms and test | `gap_fails`; section 6 | the script, for "smallest" |
| 3. Necessity | `needed`, `no_part` | nothing more |
| 4. Enumerator, counts, conjecture | sections 6 and 7 | the script, for the counts at nine positions and the search |

## 10. Commands and outcomes

Lean 4.36.0, four cores, 24 December, on `fc30442` plus this step.

| Command | Outcome |
| --- | --- |
| `LEAN_ABORT_ON_PANIC=1 lake build --wfail` | passed, 1974 jobs, no warning |
| `lake build --no-build --wfail` | passed |
| `lake test` | passed: 39,731 declarations, no violations; the two uses of `Classical.choice` are those already on the exception list |
| `lake exe coverage` | passed: 38,325 pairs in 821 modules, 620 pin files agree. This step adds none |
| `lake exe inventory` | passed: 882 modules, no excepted edge |
| `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh` | passed |
| `python3 scripts/gen-e3-company.py --check` | passed |
| `scripts/test-checks.sh a`, `b`, `c` | passed |
| `lake env lean --run scripts/rep16/enumerate.lean` | exit 0, section 6 |

Left to CI: the self-tests of the integration scripts and `mypy`. This step doesn't change those scripts.
