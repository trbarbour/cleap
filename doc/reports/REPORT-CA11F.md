# Report: step CA11F (a bounded search that can pause)

24 December 2026 · Claude for Timothy Barbour · Brief [CA11F](../TASK-AGDA-AFTER-474.md#ca11f) · Trace [`doc/trace/CA11F.md`](../trace/CA11F.md) · Base `c524fd6` · Sources [`agda/clients/CA11F/`](../../agda/clients/CA11F), [`agda/test/refused/CA11F/`](../../agda/test/refused/CA11F), [`agda/ca11f/`](../../agda/ca11f)

## 1. Answer

**The search can stop after any number of transitions and go on later, and the final result is that of `Runtime.search`**: the same answers in the same order with the same status. This is proved for every finite tree, every fuel, every set of earlier decisions and every way of cutting the run into slices. Going on uses only what is pending. The root isn't searched again.

**The answers at a pause are the beginning of the final list.** An occurrence that a client holds keeps its place and its source derivation. More fuel doesn't give this: it may put new answers before old ones (CA10E).

**A pause isn't a cut.** They are different values of different types here, and absence can be concluded from neither.

**Slicing costs nothing that I could measure in time**, down to one transition per slice. It allocates 1 to 6% more there than one run does. What is pending is proved to be at most one item more than the fuel, and at most one more than the height of the tree.

The runtime and all shared modules are unchanged. All seven modules are in the compatible core.

## 2. The machine

`Machine` is what runs. A state has the answers so far, the status seen so far, and the frontier: a list of pending items, the leftmost first. **Each item has a subtree, its own remaining fuel and the decisions of its own path.** One transition takes the first item:

| The subtree | What happens |
| --- | --- |
| An answer | It is added to the answers |
| A failure | The item is dropped |
| A choice decided on this path | The item goes on with that side, at the same fuel |
| An open choice, no fuel left | The item is dropped, and the status seen becomes `cut` |
| An open choice, fuel `n+1` | Two items take its place, left then right, each with fuel `n` and its own decision |

`resume q` makes at most `q` transitions and stops at once when nothing is pending. So there are two budgets: fuel belongs to a path and limits what can be found, and the quota belongs to one call and limits only when it returns.

## 3. What a suspended state means

`⟦ σ ⟧` is the outcome that the whole search will have. It is the answers so far, followed by the results of `Runtime.search` on the pending items, with the cut that was already seen.

| Law | Name | How it is proved |
| --- | --- | --- |
| One transition keeps the meaning | `step-means` | By cases. Only an open choice needs more than `refl`, and there it is associativity of `join` |
| Any quota keeps it | `resume-means` | Induction on the quota |
| Quotas compose: `resume q (resume p σ) ≡ resume (p + q) σ` | `resume-+`, `slices-resume` | The same. The two states are equal, and not just their meanings |
| A drained run reports what the search returns | `agrees` | From the rows above |
| The answers so far are a prefix of the final ones | `prefix-of-search` | The meaning, read again |
| A cut that was seen before the pause is final | `cut-is-final` | `both` never forgets a cut |
| Taking the answers out at a pause loses and repeats nothing | `collect-means` | By cases |

## 4. Draining, and what is kept

**`work` is exactly the number of transitions that are left.** Each transition takes one unit (`work-left`), so a quota drains a state if and only if it is at least that number (`drains`, `drains-only`). Computing `work` walks the same paths as the search. `size` counts the nodes of the pending subtrees and is always enough. `finish` uses it, so every state can be drained, and `finish-agrees` says that the result is the search's.

**At any pause at most `fuel + 1` items are pending, and at most `height + 1`** (`pending≤fuel`, `pending≤height`). A tree whose choices lie down the left side reaches the bound: 4 items at fuel 3 (`four-pending`), and 301 at fuel 300 in the compiled run. The study's own queries put their choices on the right and never had more than 4.

## 5. An occurrence across a pause

`Labelled` is the same machine carrying evidence. Each pending item knows how a derivation in its subtree becomes one of the whole tree, or of whatever a fixed translation sends that to. Each answer is emitted with its own derivation. **This reader is built as the machine runs**, and is independent of `Runtime.sound`.

- **Without its labels it is the machine that runs** (`resume-erase`).
- **Its reader is the search's own**: it gives each position what `sound` gives (`prefix⁺`, `final-reads`).
- **A held position stays**: `carry` takes a position to the later state, with the same derivation (`carry-reads`) and at the same place in the list (`carry-index`).
- **No occurrence is there twice**, at a pause or after a cut (`once`). A drained and exhausted run has them all (`all`).

`Linked` does this for any of CA10J's generated programs, through their one translation. The generated `twoWayPair` yields the pair of zeros twice, with the choice met again on each side. It takes five transitions. After three, one pair is held and the other is pending. After five, the held pair has the same position and source derivation, and the new pair has another (`held-reads`, `next-is-another`).

## 6. Pause, cut and exhaustion

The review's tree has a success on the left and a choice between two failures on the right. Its list is `[1]` in all three cases:

| Run | Phase | What may be concluded |
| --- | --- | --- |
| Fuel 2, after 2 transitions | `paused` | This list is the beginning of the result. More quota will settle the rest |
| Fuel 1, drained after 3 | `finished cut` | Only that 1 is an answer. More quota changes nothing (`residual-stays-cut`); that takes more fuel |
| Fuel 2, drained after 5 | `finished exhausted` | 1 is the only answer |

A run can also be paused and already known to be cut (`known`).

`Session` puts this in types. A session is a state together with the proof of what it stands for, so it can't be mixed with another tree or fuel. Its report is `waiting`, `partial` or `every`, and only `every` gives absence. **CA10A's `Answers` can't describe a pause**, since its outcome has a status and neither one is right. `Linked.served` gives that certificate for a drained run only.

## 7. What fails

Each fault is a function in `Controls`, with its wrong result computed beside the right one.

| Fault | Result |
| --- | --- |
| Going on from the root, with the answers kept | The 7 found before the pause comes twice: `[7,7,7]` for `[7,7]` |
| The pause recorded as a cut | An exhausted search reports `cut` for ever |
| Pending items given the fuel of the whole run | Answers that this fuel doesn't reach, and `exhausted` for a cut run |
| Decisions left out of the pending items | A choice met again is open again: `[0,2,3]` for `[0,3]` |
| The right side given the left side's decisions | `[0,2]` for `[0,3]`. On trees without a repeated choice it doesn't show (`leak-unseen`) |
| The right side first | The same answers in another order |

The last two are the real machine with another rule for what an open choice pushes; with the proper rule it equals `resume` (`proper-is-resume`).

Seven refused files, each with an accepted twin: `PausedIsNotFinished`, `PauseIsNotCut`, `AbsentAtPause`, `OtherOccurrence`, `LeakedDecisions`, `RefuelledItem`, `OpenQuota`.

The other cases of the brief are in `Controls` by `refl`: zero quota (`nothing-yet`), a pause between siblings (`between`, `then`), no successes (`barren-paused`, `barren-done`, `barren-cut`), and repeated decisions, on the path and before the search (`again-steps`, `decided-before`).

## 8. Compiled

`agda/ca11f/resume.py check` compiles the machine with the study's generated queries. It compares every slice with a recursive walk written in Python, which has no frontier: 1,593 requests, and 19 written by hand. All agreed. Of this step's modules only `Machine` is compiled.

Seven rounds after a warm-up, in rotating order, each output checked. Quotas are transitions per slice. Medians, with the range for time:

| Request | Way | Elapsed ms | Allocated MB | Peak live MB |
| --- | --- | ---: | ---: | ---: |
| triangle 128, fuel 129 (25,153 transitions) | search, strict join | 419 (388–527) | 27.81 | 10.39 |
| | search, waiting join | 406 (376–474) | 28.82 | 2.09 |
| | machine, one run | 434 (398–516) | 27.95 | 8.65 |
| | slices of 100 | 386 (371–521) | 27.95 | 8.77 |
| | slices of 1 | 395 (372–488) | 28.35 | 8.40 |
| | slices of 1, answers taken out | 368 (353–465) | 29.16 | 0.95 |
| independent 32, fuel 96 (37,025) | search, strict join | 81 (76–86) | 12.00 | 1.92 |
| | search, waiting join | 109 (89–112) | 14.22 | 2.82 |
| | machine, one run | 77 (75–93) | 10.02 | 1.07 |
| | slices of 1 | 78 (73–94) | 10.61 | 1.06 |
| | slices of 1, answers taken out | 73 (69–92) | 11.80 | 0.13 |
| First answer of triangle 128 | search, strict join | 390 (360–454) | 20.76 | 10.39 |
| | search, waiting join | 7 (5–7) | 0.13 | 0.08 |
| | machine, slices of 10 | 6 (5–9) | 0.15 | 0.08 |

- **Times vary by about 30% on this machine**, and nearly all the ranges overlap. I claim no difference in time between the machine, whole or in slices, and the strict search. Allocation is steady and shows the cost of a pause: 0.4 MB for 25,000 of them, 0.6 MB for 37,000.
- One median stands out: `upTo 600` in slices of 1 took 522 ms (447–549), against 413 for one run. The same slices with the answers taken out also took 413, and allocation differs by 0.02 MB. I take it for noise, and haven't shown that it is.
- **The machine gives a first answer as early as the waiting join does, on the runtime as it is.** Where no answer exists, it is no faster than the search.
- **Live memory** falls by about nine times on triangle when the client takes the answers out at each pause. Otherwise it is mostly the answers. The frontier itself is too small to see: with 301 items pending, the peak is 0.1 MB.
- Nearly all the time on triangle is looking up decisions in the list (CA10C). The machine doesn't change that.

All 81 rows are in `agda/ca11f/recorded/measured.txt`, and the raw rounds in `samples.csv`. Intel Xeon 2.10 GHz, 4 processors, GHC `-O` as Agda calls it, limits of 60 s and 4 GB; no run reached one. Nothing else ran meanwhile.

## 9. Trust

The two [audit classes](../ARCHITECTURE.md#agda-audit-classes-and-strictness) are reported apart.

| Class | Modules | Verdict |
| --- | --- | --- |
| Verified core | All seven under `agda/clients/CA11F/`, listed in `agda/ca11f/roots.txt` | CAF2's checker: in the core, exit 0. They reach 59 modules of the study and 14 of Agda's own (`recorded/roots.tsv`) |
| Executable support | `agda/clients/CA11F/Program.agda` (until step [CA11J](../trace/CA11J.md) `agda/ca11f/Program.agda`, where the audit doesn't look for safe modules) | `resume.py support`: passed. A review of its imports until CAF3 is there, and no CAF2 verdict |
| Foreign input and output, outside both | `agda/ca11f/Main.agda` | Compiled and run. It postulates `interact` |

There is no other postulate, and no new assumption.

`Program` imports `Agda.Builtin.Strict` for two loops, and `primForce` is given numbers only: the count of slices and the most items pending. Its totals are those of `CA10F.Program`, which forces them and is support too, as is `CA10J.Program`. Everything else that it reaches is core (`recorded/support.txt`). **A request for the first answer doesn't compute a total**: it is another function, and it returns after 0.15 MB of allocation where the whole run takes 28.

`resume.py support` refuses `Machine` when it imports `Strict`, and when it imports `CA10F.Program`. I tried both on copies.

The proofs concern `Machine` as Agda reads it. That the compiled program does the same rests on Agda's GHC backend and is tested in section 8, not proved. So does the statement that `carry` costs nothing at run time: `Labelled` wasn't compiled.

**With the waiting join**, five of the modules are accepted as they stand (`Machine`, `Meaning`, `Work`, `Session`, `Controls`), and so is `Labelled`. I changed the one line of the runtime on a copy, as CA10J's trial does. `Linked` wasn't checked there.

## 10. Limits

- **Finite trees, left first, at a fixed fuel**, as the brief says. A paused run can't be given more fuel: an item that was dropped at a cut is gone.
- **The quota counts transitions, not time.** One transition computes the next node of the lazily built tree and looks up one choice, and either can be long. With 100,000 calls before the first choice, 7 transitions take 19 ms.
- **A state lives in the running program.** Its subtrees are unevaluated computations, so it can't be written to a file.
- **The store is the runtime's list.** Pending items share the common part of their paths. The machine with CA10D's trie should follow from CA10D's agreement, one item at a time. I haven't done it.
- **Another scheduler** would need its own meaning. The prefix law rests on taking the leftmost item, and fails for the right-first machine as compared with the left-first list.

## 11. Reproducing this

- `agda/scripts/check.sh` covers the modules and the refused files. All of it passed on this tree before #479 and #481 were merged in: 64 sources and 96 clients accepted, 120 files refused as expected, and the compiled clients and routes answered as before. The run on the merged tree is the pull request's CI.
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca11f/resume.py check'`: a minute, mostly compiling. With `measure 7 raw.csv` it takes three. With `support` it reviews the program's imports.
- `agda/caf2/run.sh roots $(cat agda/ca11f/roots.txt)`: four minutes the first time.

## 12. Recommendation

1. **Keep the machine as the study's way to run a search interactively.** It needs no change of the runtime, and it returns control after a known number of transitions, which the waiting join doesn't.
2. **Keep pause, cut and exhaustion as three cases** wherever a client sees a search. A status of two values invites the second fault of section 7.
3. **At the joint review**, compare `work` with CA11E's price of an occurrence: the price counts fresh decisions on one path, and `work` the transitions of all paths. Then try the machine with a better store, since that is where the time goes.

No decision of Tim's is needed for this step to land.
