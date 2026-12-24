# Report: step CA11I (what the Agda study's memory figures mean)

24 December 2026 · Claude for Timothy Barbour · Brief [CA11I](../TASK-AGDA-AFTER-474.md#ca11i) · Trace [CA11I](../trace/CA11I.md) · Base `fed8504` · Sources [`agda/ca11i/`](../../agda/ca11i)

## 1. Answer

**CA8's 62 MB is right.** It is the peak resident memory of the three programs themselves on `upTo 1500`, and it is the same for all three. Started from a launcher of 2 MiB, they reach 62.3, 62.4 and 62.3 MiB.

**The way it was read was not safe, as CA10F and the review said.** The kernel's figure for a program is never below what its launcher had used, if the launcher starts it as Python does. CA8's script had used 16 MiB, so its figures for `upTo 1500` are the programs' and those for the two smaller requests are the script's own. CA8's report doesn't use the smaller ones.

**CA10F's doubt rested on a coincidence.** It saw 61 MB for an empty request and concluded that CA8's 62 MB was the script's too. The 61 MB was the peak of CA10F's own script, which had just worked out 62.3 MiB of expected answers. An empty request needs 5.3 MiB.

**A second fault came to light, in figures that nobody had doubted.** CA10C, CA10F and CA10J give "peak live memory" from runs meant to collect after every 64 KB. GHC collects much more rarely than that when much is live. Looked at closely, 36 of CA10J's 140 figures rise by more than a tenth, and one doubles. One published statement has to change (section 5).

No shared file is changed. Two patches are proposed (section 6).

## 2. What a launcher adds

Linux keeps one high-water mark for each process, `ru_maxrss`, and keeps it through `exec`. [The kernel change that introduced it](https://coral.googlesource.com/linux-mtk/+/1f10206cf8e945220f7220a809d8bfc15c21f9a5%5E%21) says that this is intended, to match BSD. So whatever was resident in the process just before `exec` counts as the program's. How much that is depends on how it was started:

| Started by | Resident just before `exec` | What is added |
| --- | --- | --- |
| `posix_spawn` or `vfork`, as Python's `subprocess` does by default | The launcher's own memory, which is shared until then | The launcher's **peak so far**, even if it gave the memory back |
| `fork`, as `subprocess` does when given a `preexec_fn` | The child's copy | Only what the launcher **still has** |

**Tested by varying both sides.** [`launch.c`](../../agda/ca11i/launch.c) is a small launcher that can hold 40, 100 or 200 MiB, or give them back before it starts the program. [`child.c`](../../agda/ca11i/child.c) is a minimal program that touches a given amount and reports its own peak, which the kernel counts afresh after `exec`. Part of the table in [`recorded/floor.txt`](../../agda/ca11i/recorded/floor.txt), in MiB:

| Launcher | Child, 0 | Child, 20 | Child, 100 | Plain, empty | Plain, `upTo 1500` | Certified, `upTo 1500` | Erased, `upTo 1500` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `fork`, 2 MiB | 1.6 | 21.6 | 101.6 | 5.3 | **62.0** | **62.3** | **62.1** |
| `fork`, 100 given back | 1.6 | 21.6 | 101.6 | 5.4 | 62.3 | 62.3 | 62.3 |
| `fork`, 100 kept | 100.4 | 100.4 | 101.6 | 100.4 | 100.4 | 100.4 | 100.4 |
| `spawn`, 40 given back | 41.5 | 41.5 | 101.6 | 41.5 | 62.2 | 62.4 | 62.1 |
| `spawn`, 100 given back | 101.5 | 101.5 | 101.6 | 101.6 | 101.5 | 101.5 | 101.5 |

The figure is the greater of the two parts, and not their sum. That rule predicts all 126 runs to within 1.5 MiB.

**The old scripts, seen the same way.** A first request started from each:

| Script | Its own peak | Reported for an empty request |
| --- | ---: | ---: |
| `agda/scripts/measure.py`, loaded | 16.9 MiB | 16.8 MiB |
| `agda/ca10f/run.py`, loaded | 19.2 MiB | 19.2 MiB |
| `agda/ca10f/run.py`, with the answers of its requests worked out | 62.3 MiB | 62.3 MiB |

**CA8's script, run again unchanged on clean copies**, prints 62, 63 and 62 MB for `upTo 1500`, and 16 MB for each smaller request. Its own peak at the end was 16.3 MiB ([`recorded/ca8-script.txt`](../../agda/ca11i/recorded/ca8-script.txt)). I ran it with one repeat where CA8 had three, which gives three runs of each program.

## 3. The replacement command

`agda/ca11i/run.sh one <program> <request>` runs a program once and prints every amount under its own name. `clients`, `compare` and `sampling` make the tables below. The same names are columns in the raw files.

| Field | Unit | Scope | What biases it |
| --- | --- | --- | --- |
| Process, peak resident | KiB, from the kernel | The one largest process among the program and the descendants it waited for, with code, libraries and stack. Not a sum | Never below the launcher's part. The kernel's counting is coarse: repeats differ by up to half a MiB |
| Runtime, most held | Bytes, from GHC | What the runtime had from the system, resident or not | Can exceed resident memory: 6.3 MB held and 5.3 MiB resident for an empty request |
| Heap, allocated | Bytes, from GHC | Everything ever allocated | None seen. Repeats agree to the byte |
| Heap, most live | Bytes, from GHC | Data in use, as seen at major collections | A lower bound. An ordinary run of a client looks 1 to 4 times |

- **The process figure carries its own warning.** The launcher reports its own peak as well. A figure that isn't above it is printed as `at most`. This is cautious: after `fork` such a figure is often exact all the same.
- **Building and running are separate**, and so are ordinary runs and runs with frequent collections. The latter are for live data alone. They take twice as long, and with CA10J's options they held 112 MB where an ordinary run holds 61.
- **A run counts only if it ended well and printed the right answers**, in order and with their status. Otherwise there is no figure. `selftest` shows this for a wrong output, an exit code, a killed program, two time limits, a time limit on a descendant, a missing program, and damaged reports. Before `clients` measures, a real client is stopped once by a heap limit and once by a time limit, and must be reported as that.
- **It judges no time and no amount of memory**, and CI doesn't run it.

## 4. The three clients

Medians of seven interleaved runs after one warm-up; the ranges are in [`recorded/clients.txt`](../../agda/ca11i/recorded/clients.txt). The programs are those that CA8 compiles, linked again with `-rtsopts` so that the runtime answers. As CA8 links them, their resident memory is the same within 0.3 MiB.

| | Plain | Certified, core | Erased interface |
| --- | ---: | ---: | ---: |
| Empty request: process, peak resident | 5.3 MiB | 5.3 MiB | 5.3 MiB |
| `upTo 600`: process, peak resident | 15.2 MiB | 15.1 MiB | 15.1 MiB |
| runtime, most held | 11.5 MB | 11.5 MB | 11.5 MB |
| allocated | 13.4 MB | 13.4 MB | 13.4 MB |
| most live | 4.4 MB | 4.4 MB | 4.4 MB |
| `upTo 1500`: process, peak resident | 62.3 MiB | 62.4 MiB | 62.3 MiB |
| runtime, most held | 60.8 MB | 60.8 MB | 60.8 MB |
| allocated | 122.2 MB | 122.2 MB | 122.2 MB |
| most live | 27.2 MB | 27.2 MB | 27.2 MB |

**So CA8's conclusion stands, and on better evidence:** running costs the same in all three clients. The evidence that the certified client carries costs nothing measurable at run time.

**Building.** Checking needs 1.4 to 2.0 GiB, generating Haskell 0.2 to 0.4 GiB, and GHC with linking 0.2 to 0.4 GiB. These are far above any launcher here. The figure for one and the same check varies, though: 1,425 and 1,587 MiB for the plain client in the two recorded runs, and 1,803 in one that I didn't keep. A difference below about a third means nothing there.

## 5. Against CA10J's harness, and the live data

Both harnesses ran one executable, CA10J's own, in turn. They agree on allocation, memory held and live data to every digit shown, for all eight requests. Median times are 0.4 to 1.4 ms lower here for the requests below 40 ms, where the clock runs in the launcher and not in Python. For the two longer ones they are 1% and 3% lower. On `upTo 1500` with the list the ranges don't even overlap. I take the reason to be that CA10J's harness wakes every half millisecond to look, and didn't test it. No comparison made inside one harness is affected.

| Request, engine | Elapsed ms: CA10J / here | Allocated MB | Held MB | Process MiB | Most live MB: CA10J's options, then closer |
| --- | ---: | ---: | ---: | ---: | ---: |
| triangle 128, fuel 64, list | 31.1 / 29.7 | 12.0 | 12.6 | 16.3 | 2.85, **4.83** |
| same, trie and waiting | 8.7 / 8.1 | 19.1 | 6.3 | 10.1 | 0.67, 0.67 |
| triangle 128, fuel 129, list | 284.9 / 281.0 | 27.8 | 23.1 | 25.7 | 10.39, 10.58 |
| same, trie and waiting | 25.0 / 23.6 | 81.1 | 10.5 | 13.4 | 2.28, 2.48 |
| `upTo 1500`, list | 4558 / 4440 | 87.8 | 60.8 | 62.4 | 27.17, 27.15 |
| same, trie and waiting | 41.7 / 40.5 | 248.6 | 7.3 | 11.3 | 0.47, 0.47 |

**Why "after each 64 KB" isn't.** The steps ran with `-G1 -A64k`. With one generation the runtime enlarges the nursery in proportion to the live data, twice over unless told otherwise. `triangle 128` allocates 27.8 MB and was looked at 10 times, not some 400. Adding `-F0.01` gives 391 looks. [`recorded/sampling.txt`](../../agda/ca11i/recorded/sampling.txt) has both for 35 requests of CA10J on its four engines.

| Statement in a landed report | With closer looks | Verdict |
| --- | --- | --- |
| CA10J §5: after 100,000 calls the trie "holds four times as much" (2.7 against 10.5 MB) | 4.8 against 11.2 MB | **Change to 2.3 times.** The trie still loses there |
| CA10J §5: `triangle 128`, list 10.4 and trie 9.0 MB | 10.6 and 10.6 | Equal. "Keeps no more alive" stands |
| CA10J and the review: both changes together take `triangle 128` from 10.39 to 2.28 MB | 10.58 to 2.48 | Stands |
| CA10D: at `upTo 600` the list's peak is "negligible" and the trie keeps 3.4 MB (from ordinary runs) | 4.4 and 4.5, on CA10J's program | **Withdraw the contrast** |
| CA10F: `triangle 64` peaks at 1.1 MB | 1.65, on CA10J's program | A lower bound |
| CA10C: at 1500 the same amount alive with and without lookups | The one with lookups is unchanged at 27.2 | Not affected as far as tested |

These too are lower bounds, from looks at every 60 to 150 KB of allocation. In a few cases the closer looks saw slightly less, by 2% at most.

## 6. Proposed changes

Both patches apply to the reviewed files, which `run.sh proposed` tests on a copy.

1. **[`proposed/REPORT-CA8.md.patch`](../../agda/ca11i/proposed/REPORT-CA8.md.patch)** keeps every old figure, says what the 62 MB is, and adds the four amounts beside it.
2. **[`proposed/measure.py.patch`](../../agda/ca11i/proposed/measure.py.patch)** makes CA8's script compare each figure with its own peak and print `at most` where it can't tell. It also asks the runtime what it held and allocated. It needs no compiler and no file of this step. I ran the patched script on the plain client: `at most 15.7 MiB` for the two small requests, 62.2 MiB for `upTo 1500` ([`recorded/patched-script.txt`](../../agda/ca11i/recorded/patched-script.txt)).

**For the joint step, beyond the patches:** add `-F0.01` to the frequent-collection options in `ca10c`, `ca10f` and `ca10j`, and correct the two statements marked above. CA10F's paragraph on CA8 should say that the method was at fault and the figure was not. Use process memory to compare whole programs, live data to compare stores, and allocation for neither alone.

## 7. What survives without CA8's original run

CA8 kept no raw record of its runs or of its script's peak, so that run can't be reconstructed. This much follows without it:

- 62 was the greater of the program's peak and the script's part. So no client used more than 62 MiB there, whatever the script had.
- The same sources, compiled again at the same pin, use 62 MiB each. So the figure was the programs'.
- The claim that the three clients need the same rests on this step's runs, and no longer on that row.

## 8. Classes, trust and limits

**No Agda module is added**, so there is no new root for either audit class. CAF2's root check passes on the 68 roots of `agda/ca10j/roots.txt`: 134 modules reached, all with `--safe -W error` and the core's options. That run was at `c524fd6`; no Agda module has changed since. The study's own check covers the unchanged pilot in CI, and doesn't read this step's files.

| Program measured | Class, by [Architecture](../ARCHITECTURE.md#agda-audit-classes-and-strictness) | Imports outside the core's list |
| --- | --- | --- |
| `clients/main/MainSearch*.agda` (CA8) | Drivers with foreign input and output, outside both classes | `Agda.Builtin.IO`, through `Interact`. The third also reaches CA8's provisional erased interface |
| `ca10j/Main.agda` | Driver with foreign input and output, outside both classes | `Agda.Builtin.IO`. It runs `CA10J.Program`, executable support, which reaches `Agda.Builtin.Strict` through `CA10F.Program` |

**Trusted:** the kernel's counts, GHC's report on itself, the C compiler and the small launcher. For `child.c` the launcher's figure agrees with what the program reads about itself.

**Limits.** One kernel (Linux 6.18) and one virtual machine, an Intel Xeon at 2.30 GHz with four cores. CA8's was at 2.10 GHz. I read of the kernel's rule in the change that introduced it and tested it here, and didn't read this kernel's source. Other systems count in other units, and macOS uses bytes. Resident memory leaves out what is swapped out; this machine has no swap. Python is 3.14 in this step's shell and 3.13 on the host where the old script ran.

**Recommendation.** Take both patches, and use the replacement command for memory from now on.

## 9. Replay

```
agda/ca11i/run.sh selftest
agda/ca11i/run.sh floor floor.csv                 # 4 minutes
agda/ca11i/run.sh sampling sampling.csv           # 4 minutes
agda/ca11i/run.sh clients 7 clients.csv           # 10 minutes, nothing else running
agda/ca11i/run.sh compare 7 compare.csv           # 3 minutes, nothing else running
agda/ca11i/run.sh proposed
agda/ca11i/run.sh one <program> 'u 600 600' -G1 -A64k -F0.01
```

Limits of one run: 120 s and a heap of 4 GB (`-M4g`). None of the measured runs reached them, so no case is censored. The flags are in each table's heading. `floor` ran before `sampling` was added to the script, and its own code hasn't changed since. The others ran on the committed scripts.
