# Report: step CA20G (repair the tripled transitions)

26 December 2026 · Claude for Timothy Barbour · Brief [CA20G](https://github.com/trbarbour/cleap/blob/main/doc/TASK-AGDA-CA20.md#ca20g) · Repairs [CA17B](REPORT-CA17B.md) and [CA18F](REPORT-CA18F.md), whose defect [CA19K](REPORT-CA19K.md) found · Trace [`doc/trace/CA20G.md`](../trace/CA20G.md) · Base `790d90cb` · New files [`agda/clients/CA20G/`](../../agda/clients/CA20G), [`agda/test/refused/CA20G/`](../../agda/test/refused/CA20G), [`agda/ca20g/`](../../agda/ca20g)

## 1. Answer

**Both searches now compute each transition once, and no landed proof had to change.** For the smallest session that is 47 computations and not 141, and for the longest one 767 and not 2,301.

**The repair is one line in each `Machine.agda`:** a private helper `once f x = f x`, put around the function that was unfolded. Proofs see through it. The compiler doesn't, so the transition is an argument and is shared.

**The brief's opaque function doesn't fit here.** I tried it. Proofs can't see through it, and `CA17B.Same` fails at once. This is why I took the helper.

**The helper depends on how this version of Agda compiles.** Nothing in the language promises it. So the count stays as a test, and the test also puts the defect back into each file and must see it. It should be run again when the pin changes. It isn't part of CI.

## 2. The change

```agda
private
  once : {A B : Set} → (A → B) → A → B
  once f x = f x

step (searching vs (item n δ t ∷ k) ws) = once lift (Keep.advance vs ws n δ t k)
```

CA18F has the same with its own names. No exported name or type has changed.

| Form of the repair | Transition in the generated `step` | Landed proofs |
| --- | ---: | --- |
| `lift (advance …)`, as landed | 3 | Pass |
| `lift`, or a new function, that matches on the record | 3 | Pass |
| Opaque function that matches on the record (CA19K) | 1 | `CA17B.Same` fails |
| **`once lift (advance …)`** | **1** | **Pass, unchanged** |

The second row is the surprise. A match on this record is the same as taking its three fields, and the compiler unfolds it in the same way.

## 3. What is proved

`CA20G.Lists` (for CA17B) and `CA20G.Tries` (for CA18F) have the old transition as a definition, and the old requests built from it. For every state, quota, growth and number of answers, the repaired function gives the same state: `step-same`, `tick-same`, `ask-same`, and `resume-same`. For the transition itself, each case is `refl`. So answers, phases, pauses within a transfer and later replies are the same.

All of CA17B, CA18F and CA19K passes unchanged, with their twelve refused files.

`Opaque` is refused: with an opaque function the same equation isn't `refl`. Its accepted twin has the helper.

## 4. The counts

GHC's counters, in a program that is built without optimisation. "Taken out" means that the repair was removed from that one file, in a copy.

| Session | Transitions | CA17B | CA18F | CA17B, taken out | CA18F, taken out |
| --- | ---: | ---: | ---: | ---: | ---: |
| `a 4 0 0 0`, all answers within 5 | 47 | 47 | 47 | 141 | 141 |
| `a 26 20 0 25`, 3 answers within 7 | 231 | 231 | 231 | 693 | 693 |
| `d 8 0 30 3`, 1 answer, any number | 767 | 767 | 767 | 2,301 | 2,301 |

- **Taking one repair out changes only that search's count.** The other stays as it is.
- **The replies don't show the defect.** In all three programs 33,101 sessions are answered as the independent account says, with a pause after each microstep of the small trees.
- **Asking again for a reply is a different mistake, and is seen by itself.** The control `twice` enters `tick` 197 times and not 66. The broken `step` enters it 66 times, as it should.
- The generated Haskell of `step` has the transition once, and three times when the repair is taken out.

CA19K's own driver now expects one computation for each transition in both searches. Its other results are as before, and it notices its five planted faults, one of which is the same defect in `CA19K.Once`.

## 5. The usual build

With Agda's usual flags the replies are right too, by their checksums. The effect of taking the repair out shows as allocation. MB for a whole run, 8,192 waiting choices, requests of 100:

| Tree | CA17B | CA17B, taken out | CA18F | CA18F, taken out | CA19K's opaque version |
| --- | ---: | ---: | ---: | ---: | ---: |
| `a 114 100 0` | 31 | 39 | 267 | 363 | 258 |
| `b 114 100 0` | 31 | 39 | 40 | 55 | 32 |
| `d 114 100 200` | 33 | 42 | 270 | 367 | 262 |

**Live data are back to the level of CA19K's version:** 39.7 MB for CA18F on the first tree and 3.5 for CA17B. CA19K's `memory.txt` has 78.1 and 6.9 for them.

**The helper isn't quite free.** It allocates about 8 MB more here than the opaque version, probably for the three fields that are taken later. Medians of seven rounds, in ms, for all requests after the first:

| Requests of 100 | a | b | d |
| --- | ---: | ---: | ---: |
| CA19K's opaque version | 9.79 | 9.65 | 61.3 |
| **CA18F, repaired** | **12.0** | **13.6** | **53.2** |
| CA17B, repaired | 34.6 | 35.1 | 2,036 |

So CA18F takes a quarter to two fifths longer than the opaque version on two trees, and less on the third. Its longest request, without collections, takes 0.12 to 0.20 ms, and CA19K's 0.06 to 0.18.

**Before the repair** CA19K measured 90.1, 22.5 and 172 ms for CA18F, and 1,349, 122 and 9,777 for CA17B. That was another machine, so the ratio isn't exact. The same run has CA19K's version at 9.23, 9.02 and 61.4 ms, close to the first row here.

Method: CA19K's `measure 7`, one warm-up and seven rounds with the order reversed in every other one, a new process for each session, every checksum compared, nothing stopped. Intel Xeon at 2.80 GHz, 4 processors, Linux 6.18, nothing else running. Raw samples: [`raw.csv`](../../agda/ca20g/raw.csv).

## 6. The older records

`agda/ca19k/recorded.txt`, `raw.csv` and `memory.txt`, and the three reports, are unchanged. They describe the sources of their time. The driver now compares with [`agda/ca20g/recorded.txt`](../../agda/ca20g/recorded.txt), which differs from the older text only in the last two columns of the counts.

For this I changed one path and two lines of help in `agda/ca19k/run.py`, besides the count and its comment. The brief lists only the counts and labels there. Without the path the driver would end with an error for a right result.

## 7. Limits

- The count is a fact about Agda 2.8.0.2 and this code. It isn't a theorem.
- The counts were taken for sessions of one family of trees.
- The charge for a microstep is as before, and so are its limits (CA18F's report).
- Other functions that take several fields of a computed state weren't searched for here. The pattern to look for is a small wrapper that uses its argument more than once, applied to a call.

**Recommendation.** Use the repaired searches directly. `CA19K.Once` can stay: it is the version with the least overhead, and its proof is unaffected. If the compiler ever unfolds `once`, take the opaque form and add an equation for it to the proofs.

## 8. Checks

| Command | Result |
| --- | --- |
| `python3 agda/ca20g/run.py record`, and `check` | Passed: three programs, [`counts.txt`](../../agda/ca20g/counts.txt) |
| `python3 agda/ca19k/run.py record`, `fault`, `memory`, `measure 7` | Passed |
| `CLEAP_AGDA_BASE=790d90cbdaf2f1a57158c51a9e8d1c71c5ebac54 agda/scripts/check.sh` | Passed, all eight parts, in about 55 minutes, with a second whole check on the same machine for most of the time |
| `agda/caf2/run.sh roots` for the two new modules, and the two repaired ones | Passed. They reach only the core's builtins |
| `scripts/check-trace.sh` | Passed |

All modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole. **Proved:** section 3. **Counted:** section 4. **Measured:** section 5. **Read from the generated code:** the table in section 2.
