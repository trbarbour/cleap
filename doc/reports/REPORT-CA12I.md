# Report: step CA12I (one descent for the lookup and both new states)

24 December 2026 · Claude for Timothy Barbour · Brief [CA12I](https://github.com/trbarbour/cleap/blob/main/doc/TASK-AGDA-AFTER-488.md#ca12i) · Trace [`doc/trace/CA12I.md`](../trace/CA12I.md) · Base `358a91a` · Sources [`agda/clients/CA12I/`](../../agda/clients/CA12I), [`agda/test/refused/CA12I/`](../../agda/test/refused/CA12I), [`agda/ca12i/`](../../agda/ca12i)

## 1. Answer

**Keeping the path of the lookup is correct, and it doesn't pay on this trie.** One descent returns the decision, or a path from which any number of new states can be made. The search with it returns the same outcome as `search n []` for every tree and fuel, with either `join`. But it is up to twice as slow as the landed search, because filling the path goes down it again and a hit has to come back up.

Medians of seven rounds, elapsed ms, with the strict `join`:

| Request | Two inserts (landed) | One path | Both states at once |
| --- | --- | --- | --- |
| `upTo 1500` | 169 | 184 | 195 |
| Shared triangle, 128 | 74 (62–106) | 66 (58–87) | 70 (64–74) |
| 3 choices after 100 000 calls | **40** | 78 | 98 |
| One decision at a key of 20 000 bits, read 200 times | **35** | 69 | 79 |
| 65 choices down the left after 10 000 calls | 198 | 184 | 201 |
| The same, waiting `join` | 199 (195–330) | **167** (162–177) | 192 |

**The one gain is memory held for right sides that wait.** On the last request the live data falls from 72 to 42 MB.

**Recommendation:** keep the lookup and the two ordinary inserts. Don't carry a path into another store on the ground that it saves a descent. The question for a later store is how long the path is, compared with the key.

## 2. What runs

`Descent.agda` works on CA10D's `Trie`, `at` and `put`, unchanged.

- **`descend i t`** gives `found v`, or `open′ p` with a path `p`. A path is a trie with one open place, written from the root down. It ends `here` at a node without a value, or `beyond` where the trie ends, with the bits that are left.
- **The path is written on the way back.** So a hit makes no path and no branch, and only a miss pays for cells.
- **`fill p v`** makes the state for `v`. It copies the nodes on the path and shares what hangs beside it. The parent and the path stay as they are.
- **`twins`** is the alternative that keeps no path. It makes both states on the way back. It is here for comparison, since it does construct a right state that nobody may ask for.

`searchBy` selects one of three ways and one of two joins. `inserts` is the landed code itself.

## 3. What is proved

In the core, with no premise on keys or tries:

- **`reads`**: `found v` means `at t i ≡ just v`. `open′ p` means `at t i ≡ nothing`, and `fill p v ≡ put i v t` for **every** `v`. The new states are the same tries, not only tries with equal lookups. Both update equations are instances.
- **`own-decision`, `parent-elsewhere`, `siblings-elsewhere`**: each new state has its own value at the key, and agrees with the parent and with its sibling at every other key.
- **`same-twins`**: `twins` returns the two states that filling the path gives.
- **`path-agrees`, `path-waits`**: from any state, the search equals CA10D's or CA10J's. **`one-result`**: all six searches equal `search n []`, so also after a cut. **`answers-by`** carries CA10A's certificate along.
- **`counted`**: a path has one cell for each node or leaf that the lookup saw, and gives one new node for each bit of the key and one more.
- **`no-call-saved`**: making a state from the path never takes fewer calls than `put`. It takes one more where the trie had ended.

`no-call-saved` is the reason for the result. A state needs a new node at every place on the way down, so something has to visit each place for each state. The path replaces two descents of the key by two descents of the path, and has to be written first.

## 4. Controls

By `refl`: the empty key, open and decided; a key that ends at an inner node without a value (`inside`), and one with a value; a value put above a longer key, which keeps its own (`put-above`, `root-above`); one path used twice with the parent unchanged; repeated decisions; a cut on one side.

Each refused file has an accepted twin in the same file:

| Refused | Fault |
| --- | --- |
| `LeakingSibling` | The state in which the left side ended is handed to the right: an answer is lost and the status says exhausted |
| `StalePath` | A path is used after another decision was made, and takes that decision back |
| `ForgottenBeside` | The path drops the tries beside it |
| `ForgottenBelow` | A value put above others drops them |
| `CrossedSuccessor` | The state for one side is claimed to be the update for the other |

`StalePath` is the new risk of this design. A path belongs to one trie, and its type doesn't say which. The two faults of forgetting can't be seen in the lookup that made the path (`unseen`).

## 5. Counts

The tally evaluates everything. An account in `run.py` that builds no trie gives the same seven numbers for 18 cases.

| Request | Descents of a key: inserts, path | Choices | Nodes seen | Nodes built | Path cells | Most cells waiting |
| --- | --- | --- | --- | --- | --- | --- |
| `upTo 1500` | 4 500, 1 500 | 1 500 | 2 250 000 | 4 503 000 | 2 250 000 | 2 999 |
| Triangle 128 | 33 536, 16 768 | 16 768 | 1 484 928 | 1 530 624 | 736 128 | 259 |
| 3 after 100 000 calls | 9, 3 | 3 | 400 013 | 1 200 036 | 400 013 | 200 007 |
| Key read 200 times | 203, 201 | 201 | 4 000 201 | 40 002 | 1 | 1 |
| 65 down the left, 10 000 calls | 195, 65 | 65 | 1 284 097 | 2 608 450 | 1 284 097 | 1 284 097 |

The nodes built are the same in all three ways. With `path`, each of the saved descents of the key is a descent of the path instead.

GHC's profiler counts the entries of the compiled functions (`recorded/entries.txt`). `at` and `descend` are entered equally often, and exactly as the tally says.

| Request, waiting `join` | Inserts: `at` + `put` | Path: `descend` + `fill` + `put` | At once: `twins` + `put` |
| --- | --- | --- | --- |
| `upTo 300` | 90 000 + 89 700 | 90 000 + 89 401 + 598 | 90 000 + 598 |
| Triangle 32 | 27 424 + 13 152 | 27 424 + 12 720 + 736 | 27 424 + 736 |
| `upTo 300`, first answer only | 1 + 0 | 1 + 0 + 0 | 1 + 0 |
| Triangle 32, first answer only | 9 + 4 | 9 + 1 + 4 | 9 + 4 |

- **An unused state costs little already.** On `upTo` the left state is never looked at, so the landed search enters `put` for one side only. That leaves less to save than the tally suggests.
- **A first answer doesn't force the unused state.** On `upTo` nothing is filled at all. On the triangle `fill` is entered once, and `put` as often as in the landed search. The calls aren't counted by side, so for the triangle this is an inference.
- **`twins` does save calls**, almost half on `upTo`. It is no faster, so calls aren't what decides the time here.

## 6. Time, allocation and memory

One host, one build, 26 requests, one warm-up and seven interleaved rounds, each output compared before and during. No run was censored or skipped. Limits, flags and ranges are in `recorded/measured.txt`, raw samples in `recorded/samples.csv`.

**Heap and stack.** `at` runs in constant stack. `descend` has to come back, so it uses stack for each level, and GHC takes stack from the heap in pieces that count as allocated. `run.py stack` separates the two:

| Allocated MB, strict | Inserts | Path | Path without stack pieces |
| --- | --- | --- | --- |
| `upTo 1500` | 250 | 402 | 316 |
| Triangle 128 | 80 | 109 | 109 |
| 3 after 100 000 calls | 38 | 67 | 55 |
| Key read 200 times | 2.3 | 114 | 2.2 |

So a hit really writes nothing to the heap. It still takes twice as long, for the way back. On `upTo 1500` the remaining 90 MB are 40 bytes for each cell of a path.

**Memory held.** Live data in MB, sampled in separate runs with `-G1 -A64k -F0.1`. The counts of collections differ between ways and are in `recorded/memory.txt`, so read small differences with care.

| Request, waiting `join` | Inserts | Path | At once |
| --- | --- | --- | --- |
| Triangle 128 | 2.48 | 2.48 | 2.48 |
| 3 after 100 000 calls | 11.2 | 17.6 | 24.0 |
| 65 down the left, 10 000 calls | 71.9 | 42.1 | 42.5 |

On the last one, a right side that waits holds either the parent's nodes and the key (32 and 24 bytes a bit), or the path (32 bytes a cell). With 1 284 097 cells that predicts 72 and 41 MB, which is what is seen. The explanation is mine and rests on this agreement. If something else holds the key anyway, the gain disappears. Peak resident memory of the process went the same way, from 129 to 70 MiB.

## 7. Where keeping the path costs more

- **On every hit**, once keys are long: twice the time at 20 000 bits.
- **On few choices at very long keys that begin one another**: twice the time, 1.6 times the live data.
- **At a cut**: the path is written and then dropped, since the lookup comes before the test of the fuel.
- **On long keys that part early** nothing changes. With 200 keys of 20 001 bits and more, a lookup sees 9 nodes on average, and all three ways end within the start-up time. At 100 000 calls two of those keys happen to agree for 200 000 bits, and the path loses again (23 against 38 ms).

It costs less only where many right sides wait at once and nothing else holds their keys. On the triangle the ranges overlap, so I claim no difference there.

## 8. Checks and limits

- **Audit.** The six core modules in `agda/ca12i/roots.txt` pass `agda/caf2/run.sh roots`. `CA12I.Program` is **executable support**: it reaches `Agda.Builtin.Strict` through `CA10F.Program`. No core module imports it. `agda/ca12i/Main.agda` is the driver, with the only postulate, for input and output.
- **Compiled check.** 5 919 runs printed what independent accounts expect.
- **The study's whole check** (`agda/scripts/check.sh`) passes in all seven parts. Its part `studies2` found the new group: seven modules accepted, five files refused as expected.
- **Independence.** Nothing is taken from a pending branch. `run.py` uses the landed `agda/ca10f/run.py` to run programs. The base is `358a91a` as the brief fixes it.
- **Not proved:** time, allocation, stack and demand. They are observations of one compiler on one host.
- **Not covered:** a client that asks for the right side first, and any other store.

Replay: `nix-shell agda/toolchain.nix --run 'python3 agda/ca12i/run.py check'`, and `measure 7 raw.csv`, `memory`, `stack`, `entries`.

## 9. Proposed decision

Close the question for this trie, with no change to the store in use. If a later store is tried with a shared descent, first compare the length of its path with that of the key: `no-call-saved` rests on the two being equal. A type that ties a path to its trie would be needed before a path is kept across choices. Nothing here needs that.
