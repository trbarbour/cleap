# Report: step CA35L (wishes across versions of an index)

30 December 2026 · Claude for Timothy Barbour · Brief: CA35L in `doc/TASK-AGDA-CA35.md` (PR 1507) · Builds on [CA33S](REPORT-CA33S.md) and [CA34L](REPORT-CA34L.md) · Trace [`doc/trace/CA35L.md`](../trace/CA35L.md) · Base `7e6261fac493e606c37f0c6597398a549b8a5fa4` · Sources [`agda/clients/CA35L/`](../../agda/clients/CA35L), [`agda/test/refused/CA35L/`](../../agda/test/refused/CA35L), [`agda/ca35l/`](../../agda/ca35l)

## 1. Answer

A remembered clear, a wish, names a part of an index by a way of bits. CA34L writes that way in a normal form for one version of the index, and the wish ends with the version. This step asks when a form can go on to the next version.

**An old normal form can be reused exactly if nothing was lost where it stopped.** A normal form stops at the first unread place, with one 0 for all that the wish still said there. After an extension it is still right if and only if that place is still unread, or the wish ended with that bit and it was 0, or no path draws the key there (`reusable`, `only-if`).

**No key that is undrawn becomes significant.** The brief asked to test this. For one question it can't happen, by any lookups and clears, in any sibling (`kinds-agree`, `any-later`). Whether a path draws a key depends on the paths, not on what was read. With more fuel it can happen, but that is another question (`other-question`).

**So a way can be noted once and used in every version.** `noted` writes 0 at an undrawn key, as the normal form does, and keeps the rest of the wish as it was asked from the first unread place on. A noted way names in any version of the question what the wish named there (`any-version`). It also serves for the comparison: where all sessions give up a place, the noted ways have a common part that contains it (`all-give`). No second form is needed, and no original has to be kept beside it.

**What it frees.** Wishes then outlive a sibling's lookup. In the smallest case two of five places go when the sibling is released, where CA34L keeps all five (`more-freed`). In 8,540 random histories it is little: 94,375 places added up over all commands, against 94,613.

**Noting at once or only when needed frees the same places** in all these histories. Noting when needed makes 6,403 walks instead of 9,737, and up to six times fewer where a sibling reads on. But it isn't faster: its bookkeeping in the maps costs as much as it saves.

All operations, theorems and controls are in the verified core. No axiom, no change to earlier modules.

## 2. How it works

| At | Normal form (CA34L) | Noted way |
| --- | --- | --- |
| A key that no path has drawn | 0 | 0 |
| A key that some path has drawn | The bit as asked | The bit as asked |
| An unread place | One 0, and it stops | **The bits that are left, as asked** |
| Below the last key | One 0 | One 0 |

**The pool is CA33S's.** When a lookup of session n replaces version j, the wishes of the other sessions about j are asked again for the new version, by CA33S's own `clear` (`Carry.again`). Session n has the new version and no wish, so these clears give nothing back at that time. The wish of n itself ends, as before, since n uses the index. So a history of this pool is one of CA33S's for a longer list of commands, of which only the caller's own are answered.

**Two times for noting.** `at-once` notes a way when it is asked, and again for each longer index. `when-asked` leaves the wishes as they are until all other sessions with the version have wished, and only then notes them. It marks the version, so that no way is noted twice for one index.

## 3. What is proved

For one index (`Noted`):

| Statement | Name |
| --- | --- |
| If two indexes agree about each key that both have read, a way noted for the one has in the other the normal form of the wish, and drops the same index | `carried`, `carried-drops` |
| Two indexes of the same paths agree | `kinds-agree` |
| A lookup only extends an index. This holds for every index | `find-longer` |
| **After an extension the old normal form is right if and only if `Stands`** | `reusable`, `only-if` |
| It is right if the new walk passes no more places than the old one, which a program can check | `no-longer-walk` |
| Noted again for a longer index, a way is as if it had been noted there only | `noted-later` |
| **If each wish gives up a place that is there, the noted ways have a common part, and the place goes with it** | `all-give` |
| What goes with the common part is given up by each wish as it was asked | `only-all-give` |

For any request, fuel and earlier decisions (`Versions`): **after any two histories of lookups and clears, at any two limits, a way noted in the one session drops in the other what the wish drops** (`any-version`). So a stale version, a later one and a sibling's all serve.

For any history of the pool, any slots and budget, and either time of noting (`Told`):

| Statement | Name |
| --- | --- |
| Every lookup, fork, opening and refusal tells what CA31L tells for the caller's commands alone, at any two budgets | `as-in-CA31L` |
| The budget holds, and there are no more wishes than sessions | `charge-within`, `wishes-few` |
| If all sessions with a version wish, the part that is common to the ways written down has no places | `nothing-left` |

**One conjecture failed.** I expected that a normal form could be kept and only extended. It can't, since what the wish said below the unread place is gone: `later-version` has the counterexample, and `only-if` says that there is no other escape. The useful restriction is `Stands`, and the repair is the noted way.

**Not proved for whole histories of the pool:** that both times of noting give the same charges, that the wishes compared are always all noted, and CA34L's `none-in-vain` with the wishes as they were asked. For one settling the second and third follow from `all-give`. For histories all three are compared with the account in section 5.

## 4. Controls

| Case | Result | Name |
| --- | --- | --- |
| **A sibling reads on and is released.** The other session gave up the side 1 before | Three places are left, five in CA34L | `more-freed`, `EndedWish` |
| The same, with a lookup after it | The same words as CA34L | `told-the-same` |
| The neighbour: the session that wished looks up itself | Its wish ends, and all five stay | `own-lookup` |
| **A stale version.** The way 0, 1, whose side 0 isn't read | The normal form is 0, 0. Noted, it is 0, 1 | `nothing-lost` |
| After the side 0 was read | The noted way frees nothing. The old form frees a place that is still needed | `later-version`, `carried-on`, `OldForm` |
| **A key that no path draws, and one more unit of fuel** | A path draws it now, and the way must not be used there | `other-question`, `not-for-another`, `OtherQuestion` |
| A sibling keeps the index throughout | At once: four walks. When needed: none | `not-needed` |
| Then it goes | When needed: two walks, and the same places go | `then-needed` |
| The parts lie apart | The ways stay noted, and the next clear notes its own only | `marked-once` |

**Tested by hand, not in CI.** Eleven faults were put into copies of `Noted` and `Carry`, and Agda refused a proof or a control each time. In `Noted`: the bit kept at an undrawn key, one 0 at an unread place, the rest forgotten there, the other side at a drawn key, the empty way at the end. In `Carry`: no wish is asked again, wishes asked again though the version stayed, the asker's own wish carried, only the own way noted, the mark never set, ways noted while somebody keeps the version. The last one passed at first, and `as-asked-until-then` was added for it.

## 5. Compiled

**8,540 histories with 204,960 commands agree** with an account in Python that shares no code with the program. It keeps a set of places for each entry, works out anew what each wish gives up whenever the entry changes, and intersects these sets. Compared after each command are what is told, the charge, each session's family, entry and places, each wish with its way, each version with how many have it and how many wish, and the places that each walk passes. After every command it also checks that no place waits that all wishes about a version give up.

| | At once | When needed | CA34L |
| --- | ---: | ---: | ---: |
| Places in all states, added up | 94,375 | 94,375 | 94,613 |
| Times that places are given back | 2,399 | 2,399 | 2,384 |
| Walks that note a way | 9,737 | **6,403** | 9,481 |
| Places that they pass | 8,051 | **4,969** | 7,792 |

256 wishes went on to a longer index, and 155 of them gave up more places there than before. In 25 histories carried wishes charge less after some command. In 2 they charge more, since room that is free earlier can go to a longer index. After each command, noting when needed had made no more walks and passed no more places than noting at once. If old normal forms are carried instead, the sessions are others in 9 histories.

**Larger histories.** Four keys are drawn, and the keys before them by no path. In the first history all sessions but one give up half of the index, the last one makes 12 lookups, five of which make a longer index, and goes. The walks are counted in the generated code. Times are medians of seven rounds after a warm-up, interleaved, with a new process for each history and replies only.

| Keys, sessions | History | Walk, at once | Walk, when needed | At once | When needed | CA34L |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 8, 2 | **Siblings read on; 256 families** | 9,216 | 1,536 | 90 ms | 92 ms | 53 ms |
| 8, 32 | The same, 16 families | 17,856 | 2,976 | 30 ms | 32 ms | **12 ms** |
| 8, 256 | The same, 2 families | 18,360 | 3,060 | 24 ms | 26 ms | **10 ms** |
| 48, 256 | The same, 2 families | 140,760 | 23,460 | 41 ms | 39 ms | **18 ms** |
| 8, 4,096 | The same, 1 family | 147,420 | 24,570 | 656 ms | 760 ms | **111 ms** |
| 8, 2 | All ask for one place, then a lookup; 1,024 rounds | 16,384 | 16,384 | 42 ms | 59 ms | 41 ms |
| 8, 256 | The same, 8 rounds | 16,384 | 16,384 | 20 ms | 32 ms | 22 ms |
| 48, 256 | 2,048 clears, a sibling keeps the index | 0 | 0 | 47 ms | 50 ms | 57 ms |
| 48, 256 | The parts lie apart, 2,048 more clears | 105,552 | 105,552 | 293 ms | 296 ms | 301 ms |

- **Carrying costs time where many wishes are carried.** Each one is asked again for each longer index: with 4,096 sessions this takes six times as long as letting them end. The mean charge falls there from 10.7 to 9.3 places.
- **Where nothing is carried, it costs little.** The ranges overlap in most of these rows, and only differences as large as those in bold should be read as such.
- **Fewer walks don't give a faster program.** A walk is short, at most one step for each key. Asking whether all others have wished, and asking all of them again, meets more nodes in the maps: 440,421 against 395,806 in the first row.
- **In compiled code, noting at once is put off too.** Agda's compiled programs are lazy, so a way that nobody compares isn't walked (the 0 in the eighth row). The table of random histories counts the walks as the definition makes them.

**Memory.** Starting and stopping alone take 0.8 ms. The largest live data of a run are at most 9.6 MB, and within 0.2 MB of each other for the three. The one exception is 4,096 sessions that read on: 5.1 MB at once, 4.0 when needed and 4.0 for CA34L. Walks that are put off hold the older versions until they are made. Where 4,095 wishes stay over 2,048 lookups, near the end 2.9 MB are live at once, 2.8 when needed, and 3.3 for CA34L. Live data are measured apart, with `-G1 -A64k`, and near the end as the median of nine collections with `-F0.1`. No run was stopped. Everything is in [`times.txt`](../../agda/ca35l/times.txt), [`recorded.txt`](../../agda/ca35l/recorded.txt) and [`raw.csv`](../../agda/ca35l/raw.csv).

## 6. Limits

- `any-version` is about one question: the same keys, fuel, decisions and tree. A form must not go to another question, also not to the same one with more fuel. In the pool it can't, since a family keeps its question.
- Three statements about whole histories are tested and not proved (section 3).
- The number of walks for each time of noting is counted, not bounded by a proof.
- In the pool a clear that gives places back still ends the wishes that it fulfils, as in CA33S. `any-version` would allow what is left of a larger wish to go on. That isn't tried here.
- How often real sessions wish and then see a sibling read on isn't known. In the random histories it is rare.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the six modules and the three refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca35l/run.py check'`, and `measure 7 agda/ca35l/raw.csv` | As in section 5. By hand, not in CI |
| `mypy --strict agda/ca35l/run.py` | No issues |
| `agda/caf2/run.sh roots $(cat agda/ca35l/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 7e6261fac493e606c37f0c6597398a549b8a5fa4` | Passed |
| `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Proved:** section 3. **Tested:** section 4 by computation inside Agda, the first part of section 5 on finite cases. **Observed in compiled code:** the counts, memory and times. **Trusted for section 5 only:** the reader of histories, Agda's compiler, GHC and the Python account.

No module of this step declares a primitive or binds a builtin. The driver has one postulate, for input and output. There are no unresolved assumptions.

## 8. Recommendation

**If wishes are remembered at all, write them as noted ways, and never carry a normal form.** A noted way costs the same walk, serves the same comparison, and stays right.

**Carry them only where places are scarce.** It frees more than CA34L, but each longer index then costs work for every wish, and in random histories the gain is a quarter of a percent. If they are carried, note them at once. That is simpler, frees the same, and wasn't slower. The marks of the other way save walks that hardly cost anything.
