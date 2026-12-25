# Report: step CA14B (a policy that drives a bounded search)

24 December 2026 · Claude for Timothy Barbour · Brief [CA14B](../TASK-AGDA-AFTER-528.md#ca14b) · Trace [`doc/trace/CA14B.md`](../trace/CA14B.md) · Base `996a0f8` (#528) · Sources [`agda/clients/CA14B/`](../../agda/clients/CA14B), [`agda/test/refused/CA14B/`](../../agda/test/refused/CA14B), [`agda/ca14b/`](../../agda/ca14b)

## 1. Answer

**Yes.** A policy that gets only the new answers, the phase and data of its own can drive CA11F's machine to the end, or stop it. The state stays inside a loop. No type that the policy or its caller handles mentions it.

For every policy, tree, fuel and set of earlier decisions, this is proved:

- **When the policy stops, what was returned is the beginning of the search's answers**, in order and with duplicates.
- **When the run completes, the returned list and status are exactly those of `Runtime.search`.** The last chunk is always returned.
- **Every run ends.** The policy can ask for more at most `work` times, where `work` is the number of transitions that the search takes.

**The proof of termination costs nothing before the first chunk.** The loop recurses on a proof about `work`, and Agda leaves this proof out of the compiled program. A loop that is given `work` as a number of rounds does look at the whole tree first. I ran both.

The runtime, CA11F and all shared modules are unchanged. The five new client modules are in the compatible core.

## 2. The smallest example

`twins` is one choice between two answers `4`, so the search takes three transitions. The policy `first` asks for one transition at a time and stops at the first answer:

```agda
first : {A : Set} → Policy A ⊤
first = policy tt λ { _ [] _ → tt , more 0 ; _ (_ ∷ _) _ → tt , stop }

one-of-two : consume first 1 [] twins ≡ ([] ,, [] ,, last (4 ∷ []) stopped tt)
```

There are three chunks, and the second `4` is still pending. A policy that never stops gets `[]`, `[]`, `4`, `4` and the ending `completed exhausted`.

## 3. What a client writes and gets

`CA14B.Client` exports everything that a client needs.

| Part | Meaning |
| --- | --- |
| `Policy A P` | Initial data of type `P`, and a function from the data, the new chunk and the phase to new data and a request |
| `Request` | `stop`, or `more q`, which allows `q + 1` transitions. A quota of zero can't be written |
| `Run A P` | The chunks, one for each time that the policy was asked; the ending; the policy's last data |
| `Ending` | `stopped`, or `completed s` with the search's status |

The policy is asked for the first time before any transition, with an empty chunk, so it chooses the first quota too. It is asked for the last time when nothing is pending. It then sees `finished s` and the last chunk, and its request is ignored. **So `stopped` always means that work is pending**, and a policy that stops at the very moment of completion still gets `completed`.

A chunk is taken out of the machine before the policy sees it. An early stop therefore returns every answer found so far, and nothing is left in a buffer.

## 4. What is proved

All in `CA14B.Correct`, for `consume π n δ t`.

| Theorem | Statement |
| --- | --- |
| `at-stop` | If the ending is `stopped`, some list `later` has `given run ++ later ≡ answers (search n δ t)` |
| `at-completion` | If it is `completed s`, then `outcome (given run) s ≡ search n δ t` |
| `at-exhaustion` | If `s` is `exhausted`, the positions of each value in the returned list correspond one to one to its derivations. Only here can absence be concluded |
| `consume-follows` | The chunks returned are those that the policy was shown, each once and in the same order, and the run did what the policy answered |
| `consume-asks` | The number of requests is at most `work (start n δ t)` |
| `consume-stops` | It is less when the run was stopped |
| `Occurrences.derivation`, `distinct` | Each returned position has a derivation, and two positions never have the same one, also after a stop |

There are no assumptions about the policy. It can be wasteful, but it can't change the answers.

## 5. The bound and what it demands

The brief asked if constructing the bound forces the tree before the first chunk. I looked at it in two ways.

**In the core, by computation.** The run of `first` on `choice a (ret 4) t` is equal by `refl` to the three chunks above **with `t` a variable** (`rest-unseen`). So nothing up to the stop depends on the right child. The same holds for the first three chunks of a run that isn't stopped (`rest-unseen-yet`).

**In a compiled program.** `agda/ca14b/Main.agda` uses a right child that ends the program with an error as soon as it is looked at.

| Case | Result |
| --- | --- |
| Stop at the first answer | `. . 1. stopped`; the child isn't looked at |
| Print the first answer of a run that would go on | `1.`; not looked at |
| Stop before any transition | `. stopped`; not looked at |
| Run to the end | The error, so the child is really there |
| A loop of 2 rounds | `. 1. incomplete`; not looked at |
| The same loop with `work` as its number of rounds | The error, and nothing printed before it |

In the generated Haskell the proof is `erased`; the script checks this. It is what this version of Agda's GHC backend does, and I know of no promise that it stays so. That is why the script tests it.

What stays unknown: the time and the memory of a run. One transition computes the next node of the tree, and this can take arbitrarily long. A quota limits transitions, not time.

## 6. Policies on small trees

All in `CA14B.Controls`, with results written by hand and checked by `refl`.

| Case | Name | What it shows |
| --- | --- | --- |
| Adaptive quota on a failing prefix | `grows` | Five transitions without an answer. Quotas 1, 2 and 4, larger after each empty chunk |
| Adaptive quota between failures | `small-again` | The quota goes back to 1 after an answer |
| Stopped inside a failing prefix | `gave-up` | Nothing returned, though the search has two answers |
| Cut with work pending | `cut-passed`, `stopped-there`, `cut-at-the-end` | The policy sees a pause until the end, then `finished cut` |
| Ends on the last transition | `on-the-last`, `one-short` | The last chunk is returned, with the right quota or one that is too large |
| Stop at completion | `too-late`, `in-time` | `completed`, and `stopped` one transition earlier |
| Zero progress | `idle-stays`; refused `ZeroQuota` | `resume 0` repeated any number of times leaves the state as it was |
| An old state used again | `replayed`, `not-from-a-run` | With the states in hand, a client gets `2` twice. No completed run gives that |

Four files are refused as expected, each with an accepted twin: a policy that takes a state, a loop step without progress, the completion theorem for a stopped run, and absence from a cut search.

`agda/ca14b/mutants.py` puts six faults into copies of the loop. All are noticed:

| Fault | Refused in |
| --- | --- |
| The last chunk is dropped | `Correct.round-says` |
| A stop loses the chunk | `Correct.round-follows` |
| A completed run is called stopped | `Correct.round-says` |
| A cut is called exhausted | `Correct.round-says` |
| Chunks are left in the state | `Loop.round` |
| `more q` allows `q` transitions | `Loop.round`: there is no proof that it ends |

The second fault is the reason for `consume-follows`. A run that loses its last chunk at a stop still returns a beginning of the answers, so `at-stop` alone accepts it.

## 7. What the proof can't promise

- **Repeated runs.** A theorem speaks of one run. Two runs of the same search give two lists, and a client that sends both on sends each answer twice (`twice`).
- **Output that is lost.** The chunks are values in a returned list. If a client drops one after the run, or crashes while writing it, nothing here notices, and nothing here sends it again. This isn't exactly-once delivery.
- **Going on after a stop.** A stopped run has no state, so it can't be continued. A client that may want more has to say `more`, or start again. A stopped run also doesn't tell whether a cut was already met.
- **Interaction.** The policy is a pure function, called while the list of chunks is computed. To ask a person, a program would need a loop of the same form in `IO`. That one would hold the state too, and isn't covered.
- **Clients that go around it.** `Client` doesn't export the machine, but nothing stops a module from importing `CA11F.Machine` as well.

## 8. Trust and limits

| Class | Modules | Verdict |
| --- | --- | --- |
| Verified core | `Policy`, `Loop`, `Client`, `Correct`, `Controls` under `agda/clients/CA14B/` | CAF2's checker: in the core, exit 0 |
| Foreign input and output, outside the core | `agda/ca14b/Main.agda` | Compiled and run. It postulates `interact` and the child that fails |

There is no other postulate and no `Agda.Builtin.Strict`. The proofs are about the loop as Agda reads it. That the compiled program does the same rests on the GHC backend.

The limits of CA11F stay: finite trees, left first, at a fixed fuel.

I used the landed CA11F and nothing from CA13, CAF5 or the pending changes of CA11J. I wrote CA13C, which studies traces of releases, so I can't claim that I haven't seen it. No code, example or proof was taken from it. **The idea overlaps in one place.** CA13C has a type `Policy` too: a function from the releases so far and the phase to the next operation, played for a given number of operations. That run hands its last state back, may choose zero quotas, and says nothing special when the number runs out. Here the loop keeps the state, always makes progress and ends by itself, with its ending in the result. This step proves nothing about arbitrary traces: `Follows` is about one run and its own policy.

## 9. Reproducing this

- `agda/scripts/check.sh` covers the modules and the refused files. All seven parts passed on the starting commit with this step. After `main` was merged (`f8abf32`, with CA11J's first changes and the audit gate) I reran the group with the new modules, the audit and the two scripts below. The pull request's CI runs the rest.
- `agda/caf2/run.sh roots clients/CA14B/{Policy,Loop,Client,Correct,Controls}.agda`: exit 0.
- `python3 agda/caf3/gate.py check`: the audit gate, with this step's lines in `agda/caf3/inventory/CA14B.tsv`: exit 0.
- `nix-shell agda/toolchain.nix --run "python3 agda/ca14b/demand.py"`: section 5, under a minute.
- `nix-shell agda/toolchain.nix --run "python3 agda/ca14b/mutants.py"`: section 6, under a minute.

## 10. Recommendation

1. **Offer the policy loop to clients that want a search in portions**, and keep the machine for those that must hold a paused search.
2. **Keep the bound in the proof.** Don't give a loop `work` as a number.
3. **An interactive version** should be a separate step, with a loop in `IO` as executable support.

No decision of Tim's is needed for this step to land.
