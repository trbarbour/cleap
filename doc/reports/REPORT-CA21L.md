# Report: step CA21L (the keys of a guard, gathered with an index)

26 December 2026 · Claude for Timothy Barbour · Brief [CA21L](../TASK-AGDA-CA21.md#ca21l) · Builds on [CA19F](REPORT-CA19F.md) and [CA19G](REPORT-CA19G.md) · Trace [`doc/trace/CA21L.md`](../trace/CA21L.md) · Base `c48309a1`, from before CA20F and CA20H · Sources [`agda/clients/CA21L/`](../../agda/clients/CA21L), [`agda/test/refused/CA21L/`](../../agda/test/refused/CA21L), [`agda/ca21l/`](../../agda/ca21l)

## 1. Answer

**With an index, a guard's keys are gathered without comparing any two of them, and the list is exactly CA19F's.** CA19F walks along the kept keys for each new one. The replacement asks CA19G's landed index instead. The lists are proved equal, key by key and in order. So every unknown keeps its number, and answers, status and evidence are the same for every offer.

**It pays where keys repeat.** For `weighed-in`, where the second draw reads the first again, a request takes 14 ms instead of 28. Where all keys differ, gathering is a small part of the request, and the solver's own index matters more: 8 ms instead of 14.

**I found no case where it is slower.** For one to four keys there is no difference that I could measure. From eight keys on the index is ahead.

**The brief speaks of the first occurrence, and CA19F keeps the last.** `distinct` goes from the right. In `p, q, r, p` the first unknown is `q` and not `p`. I kept the landed order, because the solver's unknowns are positions in that list. For 231 of the 2,784 queries compared, keeping the first places would give another numbering.

It is a study in the verified core. CA19F is unchanged, and nothing is adopted.

## 2. What is proved

| Statement | Name |
| --- | --- |
| The index knows the kept keys and no others | `Distinct.gathered` |
| **The list is `distinct`'s, for any keys** | `same-distinct` |
| So it is CA19F's `keys-of`, for every guard | `same-keys` |
| The quick report is the same, in both parts | `Right.same-quick`; `told-same` for the status |
| The settled outcome is the same, with or without the solver's index | `same-whole`, `same-whole-with` |
| So the answers and the outcome are the reference's, and a status that is named is right | `answers-indexed`, `outcome-indexed`, `told-indexed` |

No reindexing is needed, because the lists are equal and not only alike. The evidence for skipped subtrees is CA19F's, on the same list.

Two wrong versions are refused, each beside an accepted twin:

- **`SiblingsMerged`**: an index that forgets a key's last bit takes two siblings for one, and loses a key.
- **`FirstPlace`**: the same keys at their first places. No key is lost, and the first unknown is another one.

## 3. Counts

GHC's counters (`-fhpc`), with a process for each request. An account in Python predicts the comparisons and the steps in the index, and the runner demands that they agree.

**Lists of keys alone.** "Long" keys are like the generator's, each two bits longer than the one before. "Short" ones differ in ten bits. The steps to put a key in are those that a later look needs, because Agda's compiled program puts the rest off.

| Keys: met, kept | Along the list: comparisons, bits | Index: steps to look, to put in |
| --- | ---: | ---: |
| 1 long | 0, 0 | 1, 0 |
| 4 long, different | 6, 32 | 22, 18 |
| 16 long, different | 120, 1,600 | 286, 270 |
| 64 long, different | 2,016, 91,392 | 4,222, 4,158 |
| 256 long, different | 32,640, 5,657,600 | 66,046, 65,790 |
| 256 short, different | 32,640, 64,256 | 2,049, 1,793 |
| 256, 16 long ones, side by side | 360, 10,480 | 9,166, 592 |
| 256, 16 long ones, in turn | 2,160, 34,480 | 9,166, 592 |
| 256, the same long one | 255, 5,610 | 5,611, 22 |

- **The list depends on the order, and the index doesn't.** Interleaved keys cost the list six times as many comparisons as the same keys side by side.
- **The last line is the worst case for the index**: as many steps as the list compares bits.

**Whole requests, for the answers.** Comparisons of two keys, whatever they are for. All four columns use CA19G's search, so only the index differs:

| Request: keys met, kept | No index | For gathering | For the solver | For both |
| --- | ---: | ---: | ---: | ---: |
| `change`, all different: 60, 60 | 23,670 | 21,900 | 1,770 | 0 |
| `weighed-in`: 1,720, 40 | 36,872 | 1,652 | 35,220 | 0 |
| `weighed-in`, refuted at the root: 1,720, 40 | 35,220 | 0 | 35,220 | 0 |
| `bundle`, one draw bounded by another: 114, 36 | 38,168 | 36,756 | 1,412 | 0 |

**CA19F's `quick` gathers its list more than once**: refuted at the root it makes 70,440 comparisons, which is twice 35,220. Here the list is an argument. Part of the gain against `quick` comes from that.

## 4. Times

An Intel Xeon at 2.30 GHz, nothing else running, normal optimisation, one warm-up and seven interleaved rounds. Each output was compared, and no run was stopped. Medians, with the range.

**Small lists**, in microseconds for one list, with making the keys and reading every bit of what is kept:

| Keys | CA19F's list | With the index |
| --- | ---: | ---: |
| 1 long | 0.79 (0.78 to 0.80) | 0.79 (0.79 to 0.80) |
| 2 long | 1.63 (1.61 to 1.64) | 1.63 (1.61 to 1.64) |
| 4 long | 3.50 (3.44 to 3.51) | 3.48 (3.44 to 3.54) |
| 8 long | 8.45 (8.34 to 8.60) | 7.72 (7.70 to 7.95) |
| 16 long | 25.5 (25.3 to 25.5) | 18.3 (18.2 to 18.6) |
| 64 long | 625 (615 to 627) | 148 (145 to 149) |
| 256 long | 34,010 (33,648 to 34,290) | 2,970 (2,903 to 3,053) |
| 256 short | 1,188 (1,173 to 1,208) | 423 (413 to 430) |
| One long key, 8 times | 2.64 (2.63 to 2.67) | 2.42 (2.40 to 2.44) |
| 16 long, 16 times each, in turn | 384 (380 to 387) | 208 (205 to 211) |

Most of each small time is making the keys: without any gathering, four keys take 3.27. The index allocates more, about 1.2 KB for a list of four long keys, and `measured.txt` has all of it.

**Whole requests**, in milliseconds for the process:

| Request | CA19F's `quick` | With indexed keys | No index | For gathering | For the solver | For both |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `change`, 60 keys | 18.2 | 17.8 | 14.3 | 14.0 | 8.3 | **8.1** |
| `weighed-in` | 27.5 | **14.1** | 18.2 | 14.0 | 17.3 | **13.1** |
| `weighed-in`, refuted at the root | 17.7 | **8.7** | 13.0 | 8.7 | 13.1 | 9.1 |
| `bundle` | 20.4 | 20.0 | 18.2 | 18.8 | 15.1 | **14.8** |
| Six keys, or four that repeat | 3.2 | 3.1 to 3.2 | 3.1 | 3.1 to 3.2 | 3.1 to 3.2 | 3.1 to 3.2 |

The first two columns use CA15E's search and the last four CA19G's. The spread is up to 1.5 ms either way, so differences below that mean nothing. The last line is mostly the start of the process.

## 5. What was checked

- **Outputs before counts.** 2,784 queries, 77,952 requests: answers and status for four queries and seven ways. 112 kinds of key lists, 2,016 requests, key by key and in sums over several lists. All agree with accounts in Python that share no code with the Agda. The queries are written in the runner once more.
- **The counts agree with their prediction for every list and every query.** At first they didn't, for two reasons that were both mine: I had not allowed for steps that are never needed, and had given the draws other keys than the generator does.
- **A first set of times was thrown away.** The test's own way of writing a number in bits took most of the time. It is now the builtin division, and every way reads every bit that it keeps.

## 6. Limits

- **CA19F's programs only.** `same-distinct` itself holds for any list of keys.
- **All draws' keys, as in CA19F.** CA20F's shorter list, of the sum's keys, can be gathered in the same way.
- **CA15E is the version before CA20H** in the times, for the first two columns. They ask for the answers alone, which search once in either version.
- **The counts belong to this Agda and this GHC.**

## 7. Recommendation

1. **When CA19F is next revised, gather the keys with the index, once.** It costs nothing for small guards, and no proof about a query changes.
2. **Give the solver CA19G's index too.** It helps where keys don't repeat, and the two gains add up.
3. **Take CA20F's list of the sum's keys as the input.** These are independent changes.

They are inputs for the next design round. No decision of Tim's is needed for this step to land.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca21l/run.py check'`, about five minutes.
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca21l/run.py measure 7 <raw.csv>'`, on an idle machine. The samples are in `agda/ca21l/raw.csv`, the summary in `measured.txt`.
- `agda/caf2/run.sh roots $(cat agda/ca21l/roots.txt)`: exit 0.
- `python3 agda/caf3/gate.py inventory --base c48309a1`: passed.
- **Rechecked on main at `718ec4e7`**, which has CA20F and CA20H: `run.py check` passes there, and all counts above are the same, also those of CA19F. The times are of `c48309a1` only.
- `agda/scripts/check.sh`, all eight parts, runs in CI and is what this step lands on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. Trusted: Agda, GHC, its counters, and the runner's accounts in Python.
