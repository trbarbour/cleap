# Report: step CA10J (the joint step of the Agda round)

24 December 2026 · Claude for Timothy Barbour · Scope [STREAMS, "Agda after the joint review"](../STREAMS.md#agda-after-the-joint-review), handoff · Trace [CA10J](../trace/CA10J.md) · Base `fcaae8ca` · Sources [`agda/clients/CA10J/`](../../agda/clients/CA10J), [`agda/test/refused/CA10J/`](../../agda/test/refused/CA10J), [`agda/ca10j/`](../../agda/ca10j)

## 1. Answer

**The packages fit together, and nothing had to be weakened to join them.** Each result below holds for every program of [CA8](REPORT-CA8.md) and of [CA10F](REPORT-CA10F.md)'s shared workload, at every number and fuel, in the compatible core.

- **A with B.** The right-first search has CA10A's `Answers` by its own evidence. Two finished runs have the same bag, and a client that looks at labels finds each occurrence in the other list.
- **E.** The right-first search meets all of CA10E's premises about more fuel, so the laws hold of it too.
- **F with D.** The trie returns the list's outcome on the shared workload, cuts included. At n = 128 it takes 77 ms against 392 ms, and at `upTo 1500` 0.17 s against 6.6 s.
- **The `join` that waits** gives the first answer at once. With the trie it also halves the time of clients that read the answers as they come. Trying it in the shared runtime took one line, and all 136 core modules were accepted as they stand.
- **Roots.** All 68 audited roots are in the compatible core. CAF2's checker objects to two measured programs, which hold no proof (section 6).

**Four decisions are Tim's** (section 7). I recommend keeping `Answers`, using the trie and the waiting `join` in the Agda study with the present search as the reference, and adding CAF2's checker to CI. No shared file is changed here.

## 2. One source, two searches

`Linked` is a source program with its tree and **one** translation between them. `query` and `member` make one from each of CA8's queries and each member of CA10F's family.

| Fact, for any `Linked` program | Name |
| --- | --- |
| `Answers` for the right-first run, from CA10B's reader and exactness | `RightFirst.right-first` |
| It reads positions as CA10B's reader does, so it isn't a rearranged certificate | `right-follows` |
| The same bag and the same commutative score, at any two budgets that finish | `completed-bag`, `completed-score` |
| Each left-first answer, also of a cut run, has a place in the finished right-first list, with the same source derivation | `placed`, `placed-keeps`, `placed-apart` |
| At one budget that place is CA10B's mirror image | `placed-mirrors` |

**The label-sensitive client is CA10A's own, unchanged.** [`Places`](../../agda/clients/CA10J/Places.agda) compiles it with both certificates. For the pair of zeros the two printed lists are equal, and the client answers `at 1 0`: the front of one list is the back of the other. For independent draws with a cut left run it tells two equal pairs (1,0) apart. Eight requests written by hand and 162 others agree with an account that numbers occurrences by their price.

## 3. More fuel

`Progress.certified-provider` is the adapter that CA10E left open: a certificate for each budget is one of its providers. That says nothing about two budgets, so the premises are proved by the right-first search's own recursion.

| Premise or conclusion | Right-first |
| --- | --- |
| `Ordered`: the old list lies in the new one, in order, with its derivations | `right-ordered` |
| `Persistent`, and the least enough fuel, which is the left-first search's | `right-persists`, `right-enough`, `right-needed` |
| `Finishes`; an exhausted result never changes | `right-finishes`, `right-stable` |
| Growing a cut run first and placing it afterwards is placing it at once | `one-place` |

**One remark in REPORT-CA10E, section 9, is too cautious.** It says that the two searches at one cut need not contain one another. For these two they do: at one budget they return the **same** occurrences, cut or not (`across-one-budget`, from CA10B's `mirror`). So a cut left-first run lies in any right-first run with at least its fuel, finished or not (`across`). What still differs is which answer comes first.

## 4. Stores and joins

[`Searches`](../../agda/clients/CA10J/Searches.agda) puts four searches behind one name. When this was measured, three were the steps' own code: the runtime's `search`, CA10C's `postponed`, CA10D's `searchᵗ`. The fourth has the trie and the waiting `join`. Since [CA11B](REPORT-CA11B.md) the two strict ones are its fixed copy, which doesn't change with the runtime.

- **`one-outcome`**: all four return the runtime's outcome, for every tree and fuel.
- **`answers-by`** carries the certificate to each. A client's evidence names no search, so nothing about positions is proved again.
- **`closed-by`**: on the shared workload each returns CA10F's closed form.

**The workload finds a fault that `upTo` hides.** CA10D's mutant hands the decisions of one side to the other. It is right on `upTo` in the case tried, and wrong on `triangle 2` (`leaks-unseen`, `leaks-seen`).

**CA10C's control without lookups can't be used on the shared workload.** It takes a choice met again for an open one, so it searches another program (`no-bound`). There the bound comes from GHC's profile: `sameID` has 93% of the list's time at n = 128, and 97% on `upTo 600`.

## 5. Measurements

**All identifiers in the tables are made by the generator**, as CA10C asked, except in the two rows on layout. Before any timing, 3,024 runs printed what was expected: CA10F's 21 vectors and 244 other cases, cuts included, on all four searches. Twelve counts of steps agree with a separate Python program that rebuilds the trees.

Medians of seven interleaved samples after one warm-up, elapsed milliseconds, with ranges. Starting the program takes about 5 ms of each. The client reads every answer, then the status.

| Request | List (today) | List, waiting | Trie | Trie, waiting |
| --- | --- | --- | --- | --- |
| `triangle 32` | 7.0 (6.5–7.8) | 7.1 (5.8–8.1) | 6.3 (5.8–8.7) | 6.2 (4.6–7.0) |
| `triangle 64` | 35 (33–42) | 32 (29–38) | 14 (11–15) | 10 (9–12) |
| **`triangle 128`** | 392 (365–504) | 346 (331–442) | 77 (57–89) | 36 (33–43) |
| the same, fuel 64 (a cut) | 49 (37–56) | 38 (30–42) | 28 (21–31) | 14 (11–15) |
| its second field alone | 278 (226–308) | 228 (199–274) | 65 (49–69) | 28 (23–34) |
| its first field alone | 10 (8–11) | 10 (8–11) | 5.8 (5.2–6.7) | 5.9 (4.9–6.5) |
| independent draws, n = 16 | 8.8 (7.5–9.1) | 9.2 (7.1–9.8) | 7.4 (5.8–7.7) | 7.1 (6.5–8.0) |
| `upTo 100` | 6.7 (6.0–7.3) | 7.3 (5.8–7.9) | 5.2 (4.4–6.1) | 5.3 (4.7–6.1) |
| `upTo 600` | 412 (394–531) | 380 (373–502) | 28 (22–31) | 14 (12–17) |
| **`upTo 1500`** | 6588 (6058–7794) | 6613 (6037–7672) | 171 (156–223) | 57 (54–76) |
| **three choices after 100,000 calls** | 18 (13–19) | 17 (15–19) | **44 (34–49)** | **47 (35–49)** |
| `upTo 1500`, first answer only | 7140 (5824–7992) | 5.7 (4.9–6.1) | 122 (94–138) | 5.6 (4.8–6.3) |
| `triangle 128`, first answer only | 430 (340–492) | 5.8 (5.0–6.3) | 60 (43–72) | 5.3 (4.7–6.5) |

| Memory, MB: allocated / peak live | List | List, waiting | Trie | Trie, waiting |
| --- | --- | --- | --- | --- |
| `triangle 128` | 28 / 10.4 | 29 / 2.4 | 80 / 9.0 | 81 / 2.3 |
| `upTo 1500` | 88 / 27.2 | 87 / 0.4 | 250 / 27.2 | 249 / 0.5 |
| three choices after 100,000 calls | 10 / 2.7 | 10 / 2.7 | 38 / 10.5 | 38 / 10.5 |

**Correction (step [CA11I](REPORT-CA11I.md), 24 December).** The peaks above were seen by fewer collections than we thought, and are lower bounds. Closer looks give, in the same order of columns:

| Peak live, MB, looked at more often | List | List, waiting | Trie | Trie, waiting |
| --- | --- | --- | --- | --- |
| `triangle 128` | 10.6 | 2.5 | 10.6 | 2.5 |
| three choices after 100,000 calls | 4.8 | 4.8 | 11.2 | 11.2 |

`upTo 1500` keeps its figures. So the trie holds 2.3 times as much in the last row, and not four times.

**What the store does.**

- It pays where one path has many decisions. There is little to see below about 30 decisions, where the program's start hides everything.
- It allocates about three times as much and keeps no more alive, except in the case where it loses.
- **The loss that CA10D reported also occurs in a generated program.** [`Late`](../../agda/clients/CA10J/Late.agda) calls itself 100,000 times before three choices. Its identifiers are 200,000 bits long and each begins with the one before. The trie takes 2.4 times as long and holds 2.3 times as much (corrected by CA11I; we first wrote four times). At 1,000 calls there is no difference to see. A trie with compressed paths should avoid it, and hasn't been built.
- The counts explain the gain. `triangle 128` makes 16,768 lookups. The list compares 59.5 million times, and the trie visits 1.5 million nodes and copies as many.

**What the waiting `join` does.** It depends on what the client asks for first.

- *Answers first*: the first one arrives at once, and on this workload memory stays flat, since answers are dropped as they are read. On a full binary tree, a client that reads all answers and then the status holds twice as much as with the strict `join` ([CA11B](REPORT-CA11B.md), section 5). With the trie this halves the time or better.
- *Status first*, as CA8's own client does: nothing is gained, because the status needs the whole search. Memory is that of the strict `join`. The medians for `upTo 1500` are 10% and 16% higher (7.0 against 6.4 s for the list, 208 against 179 ms for the trie). The ranges overlap, so this may be variation or a small real cost. For `triangle 128` they are equal within 4%.

**Layout matters for both stores**, and changes no conclusion. With the same words as separate lists, `upTo 900`'s chain takes 5.2 s in place of 1.6 with the list, and 77 ms in place of 24 with the trie.

**Limits.** One shared virtual machine (Intel Xeon at 2.10 GHz, four cores), Agda 2.8.0.2, GHC 9.12.4 with Agda's `-O`. We claim no differences below about 30%. The workload is still one family of synthetic programs. Peak live memory is from one separate run with frequent collections. No run reached the limits of 60 s and 4 GB.

## 6. Trust

`agda/caf2/run.sh roots` on [`roots.txt`](../../agda/ca10j/roots.txt) exits 0 for 68 roots: CAF2's 15, every module of CA10A to CA10G that isn't a measured program, and this step's. They reach 120 modules of the project.

**The first run, over all 70 modules, exited 1.** `CA10F.Program` imports `Agda.Builtin.Strict`, which isn't in the checker's list of builtins, and this step's `Program` imports `CA10F.Program`. Both only print results, and no proof imports them. I left the list alone, since widening it relaxes a trusted check, and I list the two programs as outside the audited core.

Nothing is postulated in the proofs. The drivers postulate input and output. The runs also trust Agda's backend, GHC and the scripts. The proof starts at the generated source term, as before.

**CA10G, considered for reuse:** I agree with its advice to move nothing yet. No proof here needed `then≅` or `restart≅`. A second use would come from linking a generated `bind` to `>>=ᵀ`, or from Lean's Q22.

## 7. Decisions for Tim

| Question | Recommendation | For | Against |
| --- | --- | --- | --- |
| Keep `Answers` as what clients see? | **Yes**, with `Certificate` as evidence on the provider's side, and `Follows` beside each certificate | A second search and three variants met it without a change, and CA10A's client ran on them unchanged. The review's condition, independent clients without scheduler dependence, holds | `Outcome`, `Status` and `Exhausted` still come from the search's module. Moving them, as CA10A tried, needs a small change to `check.sh` |
| Use the trie in the Agda study? | **Yes, with the list as the reference** | Equal outcomes proved; 5 times faster on the shared workload at 128, 39 times on `upTo 1500` | Three times the allocation; slower for a few choices very deep in calls; one more search to maintain |
| Make the runtime's `join` wait? | **Yes** | One line, equal by `refl`. The trial accepted all 136 core modules, and `upTo 1500` gave its first answer in 3 ms in place of 6 s | No gain for a client that asks for the status first, perhaps a small cost. The runtime's text changes |
| Add CAF2's root checker and its search for switched-off warnings to CI? | **Yes** | This step shows its use: it found an import that `check.sh` lets pass | About 3 more minutes on a machine of its own. First decide whether `Agda.Builtin.Strict` may be used in programs |

The four are independent. The order of value is the `join`, the interface, the checker, the store. None of them touches Lean, and none is a step towards production.

If the trie or the waiting `join` is adopted, do both in one change to the runtime, so that the shared proofs are replayed once.

## 8. To repeat it

```
agda/scripts/check.sh                                            # the study's whole check
agda/caf2/run.sh roots $(grep -v '^#' agda/ca10j/roots.txt)      # the combined roots, 4 minutes
nix-shell agda/toolchain.nix --run 'python3 agda/ca10j/joint.py check'
nix-shell agda/toolchain.nix --run 'python3 agda/ca10j/joint.py trial'
nix-shell agda/toolchain.nix --run 'python3 agda/ca10j/joint.py profile'
nix-shell agda/toolchain.nix --run 'python3 agda/ca10j/joint.py measure 7 samples.csv'
nix-shell agda/toolchain.nix --run 'python3 agda/ca10j/joint.py printed 7 printed.csv'
```

CI runs the first of these. Every sample and each output are in [`agda/ca10j/recorded/`](../../agda/ca10j/recorded).
