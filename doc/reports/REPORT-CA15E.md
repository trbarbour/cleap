# Report: step CA15E (skip a subtree that a solver refutes)

25 December 2026 · Claude for Timothy Barbour · Brief [CA15E](../TASK-AGDA-CLP.md#ca15e) · Background [What does a constraint solver count?](../NOTE-CA13H.md) · Trace [`doc/trace/CA15E.md`](../trace/CA15E.md) · Base `b1fc737` · Sources [`agda/clients/CA15E/`](../../agda/clients/CA15E), [`agda/test/refused/CA15E/`](../../agda/test/refused/CA15E), [`agda/ca15e/`](../../agda/ca15e)

## 1. Answer

**A proved contradiction can replace the search of a subtree for its answers, but not for its status.**

**So skipping leaves the status "not known" until it is settled, unless there is fuel for every open unknown or the walked part is already cut.** The brief asked for skipping without a change of status. That holds for the settled report only, and settling may search the skipped subtree after all.

I put CA13H's store beside the decisions of the depth-first search. When the constraints that are certain below a point contradict what was decided, the subtree is skipped.

- **The answers are the same list**, with the same order and repetitions, at every fuel and for every budget of the solver.
- **The status is reported separately.** A skipped subtree goes into the report with its fuel and decisions. Then one of three things is said: the reference is cut, it is exhausted, or this isn't known without more search.
- **Settled, the whole outcome is that of the reference.** Settling costs no search if there is fuel for every open unknown. Otherwise the reference runs in the skipped subtree after all.

**What it saves depends on where the guard is known.** If a program draws 12 unknowns and then tests a contradictory chain of aliases, the reference visits 24,571 nodes and the pruned search none. Without the draws before the guard, it is 71 against none. A test that reads its unknowns one after the other already stops early by itself. These are counts and not times.

All of this is proved in the verified core. It is a study, and the runtime is unchanged.

## 2. The smallest example

`impossible` draws `x` and then asks that `x` differs from itself.

| Fuel | Reference | Failure put in its place | This report |
| --- | --- | --- | --- |
| 0 | No answers, **cut** | No answers, exhausted | No answers, status not known. Settled: cut |
| 1 | No answers, exhausted | The same | Not known. Settled: exhausted |
| 3 | No answers, exhausted | The same | Exhausted |

At fuel 0 the store knows more than the search: there is no answer at any fuel. That is another statement than "the search is exhausted", and a client may rely on the one and not on the other.

## 3. The construction

**A tree with hints.** `under cs h` promises that every success in `h` satisfies the constraints `cs`. Without its hints the tree is an ordinary one, and that is what the reference searches. So pruning isn't tied to one source language. A tree without a hint is searched as before.

**A small source language** supplies justified hints. A program draws unknowns, tests conjunctions of CA13H's atoms, makes other tests, and returns. `certain` collects the constraints that every success must pass before the next draw with two different branches. That is one walk along the text. The hint stands in front of the draws, and the tests stay where they were.

**The solver's state** is a store and the constraints that it still owes. Each check looks at `k` constraints at most. If it stops, the rest is kept for the next check, and the search goes on along the reference path. This budget has nothing to do with the search's fuel.

**The meaning of a branch** (`Way`) is given by total rows of bits. It knows no tree, key, decision or fuel. A decided key tells the store the bit of every unknown that has this key.

## 4. What is proved

| Statement | Name |
| --- | --- |
| Under any decisions, a derivation gives a row that agrees with them and satisfies the program, and such a row gives a derivation | `Source.meaning` |
| **A success behind a guard gives a row that agrees with the decisions and satisfies the guard.** This is the direction that pruning needs | `satisfies` |
| What was true of a success stays true after a check, stopped or not. So a refutation leaves no success | `check-keeps`, `refuted-barren` |
| **The same answers, at every fuel and budget**, for any tree with justified hints | `Sound.same-answers` |
| Nodes visited and nodes spared add up to those of the reference | `work-splits` |
| No skipped subtree has a derivation, at any fuel | `skipped-barren` |
| If the walked part isn't cut, the answers are all derivations, one to one. The reference may still be cut | `all-there` |
| With fuel for every open unknown, no subtree of the program can be cut | `Settled.enough` |
| What is said of the status without more search is right | `status-right` |
| **Settled, the report is the reference's outcome** | `same-outcome`; for programs `Source.pruned-outcome` |
| No function of the fuel, the decisions and the refuted constraints gives the status | `Controls.no-status` |

**No hypothesis on the keys.** Two unknowns may share a key. Then the store takes them for two, and may miss a contradiction. It can't claim a false one.

**The last row is why a certificate of impossibility can't change the status.** Before a plain failure and before a draw followed by the impossible guard, the same constraints are refuted at the same fuel. One is exhausted and the other is cut. The status depends on how the tree fails, and the certificate doesn't mention that.

## 5. Controls

| Case | What happens | Name |
| --- | --- | --- |
| `x = y`, `y = z`, `x ≠ z` | Skipped after three constraints, no node visited. The reference visits 43 | `chain-skipped`, `chain-reference` |
| A refuted branch beside one that returns 7 twice | Both sevens stay. 4 nodes are visited and 5 spared, of 9 | `both-kept`, `sibling-work` |
| One unknown drawn twice | The second draw follows the first | `followed-once` |
| Two unknowns with one key, asked to differ | Missed at first, found when the key is decided | `late` |
| A check stopped after two of three constraints | The same store for `x ≠ z` and `x = z`. The next check refutes the first on both sides, and the second keeps its two answers | `same-store`, `stopped-chain`, `stopped-loop` |
| No budget | Nothing is skipped | `no-budget` |
| `x or y`, against two bindings | The store has no word for it. The reference path fails by itself | `unsupported` |

**Refused files**, each with an accepted twin: `StoppedCheck` (a stopped check isn't a refutation), `StatusFromRefutation`, `TooLittleFuel`, `UnjustifiedHint`.

**Random programs.** 150 programs with up to four unknowns were compared with an account in Python, whose solver is a truth table and has no store. Agda agrees by `refl` on the answers, the walked status, each skipped subtree's fuel and decisions, both counts, what is said of the status, and the settled outcome. Among them are 52 with a skipped subtree, 20 whose status isn't known, and 11 where the reference is cut only in skipped subtrees. With enough fuel, the values were also compared with the rows, without any search.

**Ten faults** in the pruned search are all refused by the proofs. They include a stopped check taken for a refutation, a decision that tells the wrong bit, a skipped subtree that isn't reported, and a status that is claimed too early.

## 6. The work avoided

The program draws `n` unknowns, then asks that each equals the next older one and that the two ends differ.

| Unknowns | Reference, guard alone | Reference, draws first | Pruned: nodes | Pruned: constraints looked at |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 11 | 19 | 0 | 2 |
| 4 | 23 | 91 | 0 | 4 |
| 8 | 47 | 1,531 | 0 | 8 |
| 12 | 71 | 24,571 | 0 | 12 |

These figures are the Python account's. The proof `work-splits` covers every tree, and the comparison above checks the counting on small programs.

- **Not counted:** the walk that collects the hints, the comparison of keys, and the work of the store for each constraint.
- **The counts hold with fuel for every unknown.** There the status is settled without search. With less fuel, a client that wants the exact status may pay for the skipped part again.
- **Nothing was compiled or timed.** The counts are no claim about speed.

## 7. What the hybrid search would need

The reference here is the depth-first search at one fixed fuel. The hybrid search (CA14G) keeps the subtrees that wait and raises the limit.

- **A refutation lasts.** It mentions no fuel, so a refuted subtree that waits could be dropped for all later rounds.
- **The status of a round would change.** CA14G says "cut" while anything waits. If the last waiting subtree is dropped, the round would be exhausted where the ordinary one is still cut. So the refuted ones must be kept in the report, as here, or the client must be given the other statement: no more answers.
- **Each waiting subtree needs its own store and owed constraints.** CA14G's items hold the decisions only.
- **After a restart from the root** the refutations are lost, unless they are found again.

I didn't build or prove this.

## 8. Trust and limits

- **All six modules are verified core.** They use `--safe --cubical-compatible`, no postulate, and no strictness. They import the runtime, `Kics.Bag` and the landed CA13H, and no other study. There is no executable support.
- **The hints are trusted by the search and proved by the source.** A tree whose hints aren't justified can lose answers. `Justified` is therefore a premise of every theorem about trees, and is discharged for every program of the fragment.
- **The fragment is small:** Boolean unknowns, finite programs, and results that don't depend on the unknowns except through `draw`. Constraints aren't collected through a draw with two different branches, even if both contain them.
- **The test for the status counts all open unknowns of the context**, also those that the subtree doesn't read. So it says "not known" more often than necessary (`with-more`).
- **Work isn't bounded from above.** Every opened branch costs a check, also where nothing is ever refuted.

## 9. Recommendation

1. **Keep refutation and status apart** in any interface with a solver: the answers, the status of what was walked, and the skipped subtrees.
2. **Collect constraints ahead of the draws**, or don't prune. Without this step the gain is small.
3. **The next proof before any adoption in the runtime** is that hints from generated programs are justified: for a program made by the lifting, that every success below a point satisfies the constraints announced there. Here it is proved for a handwritten language only.
4. **After that, measure a compiled version**, on a query where nothing is refuted as well.

No decision of Tim's is needed for this step to land.

## 10. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca15e/replay.py compare'`, and `fault`, `count`. Each takes less than a minute. CI doesn't run them.
- `agda/caf2/run.sh roots $(cat agda/ca15e/roots.txt)`: exit 0.
- `agda/scripts/check.sh` with `CLEAP_AGDA_BASE` set to the base commit: all eight parts passed. The part `routes` was run twice, since the first run was stopped for lack of memory while other checks ran beside it.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged.
