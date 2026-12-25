# Report: step CA13B (does compression survive pausing and release?)

24 December 2026 · Claude for Timothy Barbour · Brief [CA13B](https://github.com/trbarbour/cleap/blob/main/doc/TASK-AGDA-PARALLEL-502.md#ca13b) · Trace [`doc/trace/CA13B.md`](../trace/CA13B.md) · Base `fc30442` · Sources [`agda/clients/CA13B/`](../../agda/clients/CA13B), [`agda/test/refused/CA13B/`](../../agda/test/refused/CA13B), [`agda/ca13b/`](../../agda/ca13b)

## 1. Answer

**Yes.** CA11F's pausing machine with CA11C's compressed trie in each pending item gives the same answers in the same order, at the same releases, with the same phase, pending count and status as the list machine. That is proved for every tree, fuel and list of quotas. The speed of compression survives too: pausing after every transition and releasing each time costs neither machine anything that I could measure.

Medians of seven rounds, elapsed ms:

| Request | Release | List | Compressed | Ratio |
| --- | --- | --- | --- | --- |
| Shared triangle, 128 | One at the end | 403 | 75 | 0.19 |
| | After each transition | 380 | 40 | 0.11 |
| 64 choices after 100 000 calls | One at the end | 2 526 | 215 | 0.09 |
| | After each transition | 2 537 | 208 | 0.08 |
| 64 keys that part after 100 000 bits | One at the end | 17 145 | 1 316 | 0.08 |
| | After each transition | 15 983 | 331 | 0.02 |
| 3 keys that part after 100 000 bits | One at the end | 22.2 | 25.6 | 1.15 |
| | After each transition | 21.3 | 24.4 | 1.15 |

**What it costs is memory, where much is pending.** With 501 items pending the compressed stores hold 5.1 MB of live data against 0.16 MB for the lists. With 1 001 items it is 20 against 0.3 MB. Lists share their tails between items. Tries copy the path to each new key.

**Decision for this consumer:** compression earns its cost, and doesn't need an optimisation of the split for that. Keep the list for few choices or very deep left sides under tight memory.

## 2. The machine

`Machine.agda` is CA11F's machine with one change. An item holds its fuel, its subtree and a `Trie Bool`. CA11C's `at` and `put` are imported, not altered. On an open choice the left item gets `put i false t` and the right one `put i true t`, both made from the same old trie.

It has the same operations: `step`, `resume` with a quota of transitions, `slices`, `collect`, `phase`, `pending`. A quota counts transitions, not time.

## 3. What is proved

All in the core, with no premise on trees, keys or tries.

- **The relation `_≈_`.** Two states are alike when their buffered answers and statuses are equal and their frontiers agree item by item: equal fuel, equal subtree, and the same answer to a lookup at every key.
- **It is preserved** by a transition (`step-alike`), any quota (`resume-alike`), successive slices (`slices-alike`), a release (`collect-alike`) and running to the end (`finish-alike`).
- **`same-session`.** For any list of quotas with a release after each, both machines release the same chunks, and show the same phase and pending count each time.
- **`finish-agrees`.** After any quota, finishing gives `search n [] x`: answers in order with multiplicity, and the status.
- **`release-agrees`.** After any session, the released chunks followed by the rest are the answers of `search n [] x`, with its status.
- **`pending≤fuel`.** At most one more item than the fuel is pending.
- **`kept≤`.** At every pause, the stores have at most twice as many nodes as the lists have bindings, counted item by item. The count doesn't see sharing, so this is **not** a bound on the ratio of live memory. Section 6 has the counterexample.

## 4. Controls

By `refl`, with results written by hand: quotas of zero and one, also in between; two equal answers released apart; a cut before the pause, which stays; a tree without answers; the same choice read again, across pauses; opposing decisions below both sides of one choice; and a split.

**The split.** Two keys part after 20 common bits. The left item's next decision splits its node, and the item that waits on the right still has its own unsplit node (`split`).

**The leak.** `Shared` keeps one table for the whole frontier and updates it in place. A waiting item brings only its own last decision.

- On `parting` and `siblings`, the left side decides the lower choice both ways, and the right side finds the last of these decisions. Answer 2 is lost, and the status still says exhausted.
- On `again` and `cut-early` the fault doesn't show. It takes a choice that comes again below both sides of another one.

| Refused file, each with an accepted twin | Fault |
| --- | --- |
| `SharedStore` | One table for all items |
| `ForgottenStore` | Stores dropped at a pause: 2 appears although it is unreachable |
| `CrossedSides` | The right item related to the left side's decisions |
| `RefuelledPause` | A paused item with more fuel related to the old one |
| `GivenTwice` | A release that leaves the answers in the state |

**In the compiled program** the wrong decision was stored for the right side. 13 of 24 requests on the triangle and 28 of 40 on `down` are then answered wrongly, and none on the other four members, which never ask for a choice again (`recorded/fault.txt`).

## 5. Checks of the compiled program

14 830 runs printed what was expected. They cover 1 480 combinations of tree, size, fuel and quota, each with five demands on both machines. One demand prints every slice with its answers, phase and pending count.

The expectation shares no code with the machines. Answers come from CA10F's inequalities. The time of each release and what is pending come from a walk over the tree in Python that has no frontier and no store. The nodes of a trie are counted from the set of keys.

## 6. Work, time and memory

**Members.** `t` is the shared triangle. `c` and `p` draw one and two numbers after 100 000 calls. `f` has keys that part only after 100 000 common bits. `u` is `upTo`. `d` has all its choices down the left, so that every right side waits. `t`, `c`, `p` and `u` are generated programs. `f` and `d` are written by hand.

**Work kept at a pause**, the most over all pauses with a quota of one:

| Request | Slices | Items pending | Bindings in lists | Nodes in tries |
| --- | --- | --- | --- | --- |
| Triangle 128 | 25 153 | 3 | 386 | 769 |
| `c`, 64 choices | 129 | 2 | 128 | 128 |
| `f`, 64 choices | 129 | 2 | 128 | 254 |
| `upTo 1500` | 3 001 | 2 | 3 000 | 3 000 |
| `d`, 500 choices | 1 501 | 501 | 125 750 | 125 750 |

The counts take each item by itself, and evaluate every store. Of these members only `d` has much pending.

**Time.** Quotas of one, 100 and everything give overlapping ranges on both machines, for each member with one release at the end.

| Request | List | Compressed | Ratio |
| --- | --- | --- | --- |
| `upTo 1500`, one release at the end | 7 904 | 200 | 0.03 |
| `upTo 1500`, release after each transition | 6 476 | 74 | 0.01 |
| `p`, 8 after 100 000 calls | 114 | 90 | 0.79 |
| `c`, 3 after 100 000 calls | 17.9 | 19.2 | 1.07 |
| `d`, 500 choices | 242 | 35 | 0.14 |
| `d`, 500 choices, first answer | 243 | 23 | 0.09 |
| `d`, 30 choices | 4.8 | 5.0 | Within start-up time |

On three choices the ranges overlap. The compressed median was above the list's in all ten such requests, by up to 15%.

**Allocation.** The compressed machine allocates more: 84 against 28 MB on the triangle, 230 against 87 MB on `upTo 1500`, and 32 against 0.4 MB on `d` 500.

**Live data.** MB, sampled in separate runs with a collection about every 64 KB:

| Request | List, one release | List, release each time | Compressed, one release | Compressed, release each time |
| --- | --- | --- | --- | --- |
| Triangle 128 | 9.99 | 0.99 | 10.06 | 1.01 |
| `upTo 1500` | 27.3 | 0.20 | 27.3 | 0.22 |
| `c`, 64 choices | 4.70 | 4.70 | 4.91 | 4.86 |
| `f`, 64 choices | 151 | 151 | 150 | **4.87** |
| `d`, 500 choices | 0.16 | 0.16 | **5.13** | **5.11** |
| `d`, 1 000 choices | 0.29 | 0.30 | **19.96** | **20.05** |

- **On generated programs the two machines hold about the same.** Buffered answers dominate when nothing is released.
- **On `f` with frequent releases, the trie lets the long keys go**, since a node keeps only the bits after the common part. The list keeps each key whole. With one release at the end both hold everything: an unevaluated answer of this handwritten tree still refers to the keys below it. This is my reading of `chain`'s definition, in which an answer is the length of the remaining list of keys. I didn't take a heap profile.
- **On `d` the trie loses.** Doubling the choices takes the live data from 5 to 20 MB, as path copying predicts: 125 750 nodes of 40 bytes are 5.0 MB. The keys begin one another here, so each update copies the whole path. The lists of all items are one list.

Peak resident memory follows: 46 against 12 MiB on `d` 1 000, and 24 against 181 MiB on `f` 64 with frequent releases. The number of collections in each run is in `recorded/memory.txt`.

## 7. Does it earn its cost here?

| If the consumer has | Then |
| --- | --- |
| More than about five choices on a path | Compressed: 1.2 to 1.4 times faster at 8 choices after deep calls, and 5 to 90 times on the larger requests |
| Few choices | The list is as good or slightly better, by up to 3 ms in 20 |
| Many pending right sides whose keys begin one another | Compressed is still 7 times faster at 500, and holds 30 to 70 times more |
| Long unrelated keys and frequent releases | Compressed, in time and memory |

The five is CA11C's crossover. I didn't measure it again on this machine. Pausing adds nothing to it, because a transition does the same lookups and updates as the unpaused search.

The figures use the split as it landed. So the decision doesn't depend on CA13's other work on the split.

## 8. Checks and limits

- **Audit.** The five core modules in `agda/ca13b/roots.txt` pass `agda/caf2/run.sh roots`. `CA13B.Program` is **executable support**: it uses `Agda.Builtin.Strict` for running totals. No core module imports it. `agda/ca13b/Main.agda` is the driver, with the only postulate, for input and output.
- **The study's whole check** (`agda/scripts/check.sh`) passes in all seven parts. It found the new group: six modules accepted, five files refused as expected.
- **Measurements.** One host, one build, 47 requests on both machines, one warm-up and seven interleaved rounds, each output compared. No run was censored or skipped. Ranges are in `recorded/measured.txt`, raw samples in `recorded/samples.csv`.
- **Not proved:** time, allocation, live memory. `kept≤` counts evaluated nodes. At run time an item holds an unevaluated update until its turn.
- **Not covered:** a client that keeps an old state and resumes it twice, a quota in time, and an early stop that abandons what is pending.

Replay: `nix-shell agda/toolchain.nix --run 'python3 agda/ca13b/run.py check'`, and `measure 7 raw.csv`, `memory`, `counts`, `fault`.

**Smallest checked witness:** `Controls.one-by-one` for the releases and `Controls.shared-loses` for the leak.

## 9. Proposed decision

Offer the compressed store for the pausing machine as a selectable alternative, with the list machine as reference. Nothing in the store in use changes by this step. If a consumer with many pending items appears, look for a store whose updates share between siblings before tuning the split.
