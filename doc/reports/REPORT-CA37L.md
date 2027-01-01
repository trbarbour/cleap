# Report: step CA37L (the regions can't be divided further)

31 December 2026 · Claude for Timothy Barbour · Brief: CA37L in `doc/TASK-AGDA-CA37.md` (PR 1637) · Builds on [CA36D](REPORT-CA36D.md) · Trace [`doc/trace/CA37L.md`](../trace/CA37L.md) · Base `d9903a84b871aaf2d4d1d959928b16f54725d6b1` · Sources [`agda/clients/CA37L/`](../../agda/clients/CA37L), [`agda/test/refused/CA37L/`](../../agda/test/refused/CA37L)

## 1. Answer

**CA36D's regions are exactly the connected components of what is known, so the partition is as fine as the ledger allows.** This is proved for every ledger that CA35S's client reaches, with any credit, budget and answers.

Two blocks are *linked* if the ledger doesn't say that they share nothing. A pair that nobody has solved is a link, too. Then:

- a path over links never leaves its region, and any two blocks of a region are connected by a path;
- however one divides the blocks of a region in two, some link goes from one side to the other;
- **one more empty pair cuts its region into at most two parts, and leaves all other regions as they were.**

CA36D had proved that nothing links two regions. That alone is true of a single region with all blocks, too. **We tried it: with `from-all` changed so that all blocks land in one region, every theorem of CA36D still holds.** Only one of its closed cases fails. CA37L's proofs refuse that change.

## 2. What is proved

| Statement | Name | For |
| --- | --- | --- |
| **A path stays in its region** | `path-stays` | Every ledger |
| **Any two members of a region are connected** | `connected` | Ledgers that say the same of a pair in both cells |
| So two members are in one region exactly if there is a path | `path-together`, `together-path` | The same |
| **No region can be divided.** If it has members on two sides, two of its members on different sides are linked, and the proof names them | `undivided` | The same |
| Wherever nothing links two sides, each region is on one of them | `on-one-side` | The same |
| **All ledgers of the client are like that** | `both-ways-after` | CA35S's client, which is also CA36D's |

**The condition is needed.** A ledger has two cells for each pair. If only one of them says that the pair is empty, the partition can put both members in one region though no path connects them. `one-sided` is such a ledger with two members. No client writes one, since each answer goes into both cells.

## 3. One more empty pair

`empty-pair` shows that the answer 0 takes away the link between its two members and no other one. From that:

| Statement | Name |
| --- | --- |
| **A region that doesn't have both members keeps exactly its members** | `untouched` |
| **Each member of the region that has both is now in the region of one of the two.** So there are at most two parts | `at-most-two` |
| If there is another way between the two, the region stays whole | `keeps-together` |
| Regions never join: each one lies in a region from before | `inside-one` |

An answer that isn't 0 takes away no link, and an answer for a triple doesn't touch the pairs (`high-triple`).

## 4. A link is not a shared tuple

| Statement | Name |
| --- | --- |
| Blocks that share a tuple are linked, for each sound ledger. So they are in one region | `share-linked`, `share-together` |
| A link stands for a shared tuple if the number of the pair is exact | `linked-share` |
| **The other way round it fails.** Of three blocks on one bit, 0, any and 1, all pairs are solved. The first and the last one share nothing, and all three are one region | `in-one-region`, `but-not-linked` |

## 5. Closed cases

All hold by `refl`, with four members unless another number is named.

| Case | Regions | Name |
| --- | --- | --- |
| Nothing is known | One | `nothing-known` |
| **A chain:** three of the six pairs are empty, and three are unknown | One | `one-region` |
| **One more empty pair in the middle of the chain** | Two of two | `in-the-middle` |
| The same at its end | Three members, and one alone | `at-the-end` |
| **The same in a ring** | One. There is a way round | `way-round` |
| A further one, with two regions | Only the region with the pair is cut | `only-one-splits` |
| All six pairs are empty | Each member alone | `all-alone` |
| No member | None | `no-member` |
| The same block twice, with three tuples | One region with two members | `twice` |
| The same block twice, with no tuple | Two regions, without a solve | `twice` |

**Refused:** two regions for the ring (`WayRound`), a link over an empty pair (`AfterTheSplit`), and the condition for the ledger that says it in one cell only (`OneSided`). Each has a passing neighbour.

## 6. Faults planted in copies

| Fault in a copy | Refused by |
| --- | --- |
| **All blocks land in one region** | CA37L's `connected`. CA36D's theorems accept it |
| Five other faults in the partition | CA36D's `Split`, before CA37L is read |
| An answer for a pair goes into one cell only | CA30R's own proof |

## 7. Limits

- **The members of an untouched region are the same, but perhaps not in the same order.** CA36S keeps them in their old order and doesn't need more.
- **The statements are about CA36D's own function.** A partition that is made in another way needs its own proof, or a proof that it gives the same regions. CA36S's kept parts have the latter, up to order.
- **Nothing new is compiled here.** There is no program and nothing to time.

## 8. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the five modules and the three refused files | Accepted, and refused with the messages they state |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca37l/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base d9903a84…` and `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

No postulate, hole, primitive or builtin binding, and no unresolved assumption.

## 9. Recommendation

1. **Rely on this in CA37S:** after an empty pair, only the queue of its region has to be cut, and into two at most.
2. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
