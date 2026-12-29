# Report: step CA34F (an inequality for what four blocks share)

29 December 2026 · Claude for Timothy Barbour · Brief: CA34F in `doc/TASK-AGDA-CA34.md` (PR 1439) · Builds on [CA33E](REPORT-CA33E.md) · Trace [`doc/trace/CA34F.md`](../trace/CA34F.md) · Base `792233c37b65f754441c27bf58c994f6867b4e09` · Sources [`agda/clients/CA34F/`](../../agda/clients/CA34F), [`agda/test/refused/CA34F/`](../../agda/test/refused/CA34F), [`agda/ca34f/`](../../agda/ca34f)

## 1. Answer

**The inequality is true, and it saves nothing.** Take two of four blocks, and the two triples that contain both. If all four share q tuples and q isn't 0, then

triple × triple ≤ pair × q

This is proved for sets of tuples that are closed: with any three tuples they have the sum of the three, bit by bit.

**The same proof shows why it can't help.** Each triple that isn't empty passes the same six tests. CA33E's interval never goes beyond the least triple. So where its upper limit is the least triple, the tests can't lower it, and 0 has to stay anyway. In 384,251 families of closed sets no end was moved.

| | Families | Different numbers | Interval with more than one number | Some number taken out | An end moved |
| --- | --- | --- | --- | --- | --- |
| CA33E's families of blocks | 8,000 | 5,811 | 27 | 1 | **0** |
| All closed sets of three bits | 316,251 | 4,341 | 1 | 0 | **0** |
| Closed sets of four to six bits, a sample | 60,000 | 16,636 | 348 | 15 | **0** |

The number of all four was never refused, as the theorem says. Only numbers between the ends go, and the union's limits come from the ends.

## 2. Why it is true

1. U and V are the two triples, and both lie in the pair P. Fix some r in U. The pairs (u, v) are sorted by the sum u + r + v, which is in P.
2. Take two pairs with the same sum, (u, v) and (u₀, v₀). Then u + u₀ = v + v₀. The bits by which u and u₀ differ are those by which v and v₀ differ.
3. Let o be a tuple of all four blocks. Then o + u + u₀ is in the two blocks of the pair and in the third one, since u and u₀ are. It is also o + v + v₀, so it is in the fourth.
4. That tuple tells u, and the sum then tells v. So at most q pairs have the same sum, and there are at most |P| sums.

**Nothing is chosen.** The first pair of a list serves as (u₀, v₀), and an empty list needs none.

**Step 3 works for any tuple o, one block at a time.** If o is in some of the blocks, o + u + u₀ is in the same ones. So the inequality also holds with a triple in place of q, if that triple isn't empty. This is the reason for the second statement.

## 3. What is proved

| Statement | Name |
| --- | --- |
| **\|U\| · \|V\| ≤ \|P\| · \|T\|** for closed P, parts U and V, and any T that isn't empty and goes along with what the differences in U and V have in common | `Bound.product-bound` |
| A list is at most q times as long as another one, if a function takes at most q of its members to each place of the other | `Fibres.at-most-each` |
| **The six inequalities,** if four closed members share something | `four-fits` |
| The number that all four share passes, and is among the candidates | `four-allowed`, `four-kept` |
| **The number of each triple passes too,** also an empty one | `triples-allowed` |
| If the upper limit is the number of a triple, it is still a candidate | `top-kept` |

The theorems hold for any four members. `OfBlocks` has them for CA27F's blocks.

**That each member is closed is a hypothesis.** CA34E proves it for blocks, independently of this step. CA34R can put the two together.

**Not proved here:** that the upper limit of blocks is the least triple whenever the interval has more than one number. It held in all 376 cases of section 1. The coordinator has a proof by hand, with powers of 2.

## 4. Controls

All hold by `refl`.

| Case | Result | Name |
| --- | --- | --- |
| **Four blocks that each say one of four bits is 1,** and a fifth bit | 4 · 4 = 8 · 2, for each of the six pairs | `tight` |
| Their interval, 0 to 4 | 1 is taken out: 0, 2, 3, 4 | `removed` |
| CA33E's even sums have the same numbers, and share nothing | So 0 has to stay | `same-numbers` |
| **Sets that aren't closed:** a pair with 3 tuples, two triples with 2, all four 1 | 4 isn't at most 3, and the right number is refused | `wrongly-refused`, `not-closed` |
| The same with a fourth tuple in the pair | 4 = 4, and it passes | `then-allowed` |
| Nothing shared, no empty triple | The products alone would refuse 0. It stays | `none-shared` |

**Refused:** the least triple taken out (`TopRemoved`), the inequality for q = 0 (`NothingShared`), and the right number of sets that aren't closed (`AnySets`). Each has a passing neighbour. Nine faults planted in `Third.agda` and `Filter.agda` were each refused by a proof.

## 5. Compared with an account of sets

[`run.py`](../../agda/ca34f/run.py) works with sets of tuples and counts what they share. It has its own formula for the interval and the tests. The compiled program gave the same limits and the same candidates for every list of numbers in section 1.

- **The inequality is often an equation** for the right number: with 664 of the 5,811 lists of numbers of CA33E's blocks.
- **Closed is needed.** Of 32,768 families of any sets, with one tuple or none of each kind, the right number is refused for 7,664 of 32,767 lists of numbers.

**Nothing was timed,** since the tests save no question. A client that used them would only do more.

## 6. Limits

- **Four members.** The proof of `product-bound` isn't bound to four.
- `candidates` lists the interval, so it is only for short ones. `allows` tests one number, for any size.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the seven modules and the three refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca34f/run.py record'` | As in sections 1 and 5. By hand, not in CI |
| `mypy --strict agda/ca34f/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca34f/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 792233c3…` and `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for sections 1 and 5 only:** the reader of requests, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 8. Recommendation

1. **Don't put these tests into a client.** They can't make the limits narrower where the upper one is a triple.
2. **CA34R should prove the rest** and not time a filter: that for closed sets the interval is one number, or goes from 0 to the least triple. `triples-allowed` is the part that concerns this inequality.
3. **Keep the inequality as a fact about blocks.** `product-bound` may serve where a pair and its triples are known and a lower limit for q above 0 is wanted.
4. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
