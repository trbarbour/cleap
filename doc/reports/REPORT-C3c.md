# Report: step C3c (rounds and parallel rounds of the pruned search)

16 December 2026 · plan: Fable's design review after step C3b (there is no TASK brief; this report records the plan) · design: `doc/DESIGN.md` D23, D25, D37 · code: `KicsLean/BranchRounds.lean`, `KicsLean/BranchPar.lean` (new) · tests: `Cleap/Tests/Rounds.lean`, `Cleap/Tests/ParPrune.lean` (new) · trace: `doc/TRACE.md` §33

> **A run returns the last round's snapshot, and a stream of witnesses.** Each round of `searchP` is self-contained (D23 as amended by the L23 review). `searchPStages` keeps the result of the last round it ran, unchanged, and beside it an append-only stream of every witnessed candidate of every round, tagged with that round's fuel. No candidate is suppressed, deduplicated or compared, so no proof needs candidate equality.

> **An exhaustive round covers every later fuel.** With a monotone branch probe (`LawfulBProbe`, proved for `N.L` and `Bool.L`), a pruned round with no narrowing cut is repeated exactly at every larger fuel (`searchP_stable`), so an exhaustive snapshot covers every solution of the program at its fuel and above (`searchPStages_complete`).

> **A parallel round keeps all of this.** `parP` forks the pruned search after a sequential prefix; each frontier node keeps its own credit, so only the node budget is split. Soundness, coverage, presence, exhaustive rounds and the work account hold as for `searchP`, and the result doesn't depend on the order in which workers finish.

Every theorem depends on at most `propext` and `Quot.sound`, and the axioms are pinned.

## 1. Plan and status

Part 1 (rounds), in Fable's stop order. All met.

| Item | Theorem or test | Axioms |
| --- | --- | --- |
| Monotone branch probe | `LawfulBProbe`; `N.L.bprobe_approx`, `Bool.L.bprobe_approx` | propext |
| Stability of the generic engine | `gbfs_stable` | propext |
| No narrowing cut: the same round at every later fuel | `searchP_stable` | propext |
| ... and coverage of every later fuel | `searchP_covers_later` | pQ |
| R1 the snapshot is one round's result | `searchPStages_last` | Quot.sound |
| R2 no stages, not exhaustive | `searchPStages_nil` | none |
| R3 with `stop`, the first exhaustive round's | `searchPStages_first` | propext |
| R4 every witness comes from a round, at its fuel | `searchPStages_witness`; presence `searchPStages_present` | propext; pQ |
| R5 fuel spent at most the stages' credit | `searchPStages_spent_le` | pQ |
| R7 an exhaustive snapshot covers every later fuel | `searchPStages_complete` | pQ |
| Tests (slice C3.3 of `doc/REVIEW-55-61.md`) | `Cleap/Tests/Rounds.lean` | |

Part 2 (parallel rounds). All met.

| Item | Theorem or test | Axioms |
| --- | --- | --- |
| Engine laws for a level and for the prefix | `glevel_inv`, `glevel_weight`, `glevel_covers`, `gprefix_inv`, `gprefix_weight`, `gprefix_covers` | propext or pQ |
| The leaf check, factored | `finishP`; `searchP_eq_finishP` (`rfl`) | none |
| Q0 valid answers | `parP_valid` | pQ |
| Q1 soundness of instances | `parP_sound` | pQ |
| Q2 coverage without a budget cut or refusal | `parP_covers` | pQ |
| Q3 presence | `parP_witnessed` | pQ |
| Q4 exhaustive rounds hold only witnessed candidates | `parP_exhaustive` | pQ |
| Q5 fuel spent at most the credit | `parP_spent_le` | pQ |
| Q6 any two completion orders agree up to order | `parP_schedule` | pQ |
| Q7 the version with tasks is the model | `parPTasks_eq` | propext |
| Tests | `Cleap/Tests/ParPrune.lean` | |

pQ = `[propext, Quot.sound]`.

## 2. What was built

- **Stages with credit.** `PStage` has fuel, nodes and credit; `fairPStages base cbase k` doubles all three at each stage (L19: every resource grows).
- **Runs.** `PRounds` holds `last` (a `PSearchResult`), `witnesses : List (Nat × Candidate α)` and per round its stage, nodes and fuel spent. `PRounds.start` uses `Flags.noRun`, so an empty run is not exhaustive. `searchPStages stop` replaces the snapshot after each round, appends the round's witnesses, and with `stop` ends after the first exhaustive round.
- **Stability.** `gbfs_stable` states, for the generic engine, that two visit functions that agree except where the first sets a condition that persists give the same run when the condition is not set. With `LawfulBProbe` the condition is a narrowing cut, giving `searchP_stable`.

- **The parallel round.** `gprefix` expands whole levels while the node budget covers them, up to the fork depth; its frontier goes to workers (`pworkers`, the frontier zipped with step C4's `split` of the budget left), each running `gbfs` from its node. A frontier node is `Branch × Nat`, so it carries its credit; the workers share no counter. A worker with no share cuts at once, so there is no sequential fallback and no silent loss. `PResult.mergeAll` joins answers and refused keys, ors flags and adds counts, in closed form; `finishP` then applies the leaf check, as `searchP` does to `pbfs`.

## 3. Tests

- B1 over credits 0, 5, 10: unresolved twice, then refuted at the guard; the run stops there (`r_b1`).
- Without `stop`, a round with no credit after an exhaustive one becomes the snapshot: unresolved and not exhaustive. The snapshot is never a mix of rounds (`r_b1_last`).
- B9 over credits 0 and 40: one witness, tagged with fuel 2 (`r_b9`); without `stop` the stream keeps one witness per round (`r_b9_stream`).
- A program whose answer needs fuel 2 (`r_grows`); B6 under `fairPStages`: stage 0 starves the leaves (as `b6_starved`), stage 1 witnesses both values (`r_b6`).
- No stages (`r_nil`); the work account on B6 (`r_b6_spent`).

Part 2:

- B6 at fork depths 0, 1 and 2 and under both completion orders: the same candidates as `searchP` up to order, the same flags and counts (`q_b6`, `q_b6_rev`, `q_b6_seq`, `q_b6_d0`, `q_b6_d2`); each worker starts with half the credit (`q_b6_credit`).
- Node budget 2: a worker with no share cuts (`q_b6_cut`).
- **Starvation** (L19): `lop`, whose left subtree is deeper, is exhaustive under `searchP` with five nodes, but the even split cuts the parallel round; six nodes suffice (`q_lop_seq`, `q_lop_starved`, `q_lop_six`). The round is cut, never wrong.
- Pruning ahead of a wide choice costs two nodes at fork depths 1 and 3 (`q_wide`, `q_wide_d3`); B1 with and without credit (`q_b1`, `q_b1_none`); the task version's row (`#eval`).

## 4. Proposals for `doc/DESIGN.md`

Not edited here; for the next design round.

- **D23.** Replace the open sentence "Suppression across rounds waits for a proof …" with: a constrained run returns the snapshot of its last round, self-contained, and an append-only witness stream tagged by fuel; presence claims are about the program at that fuel (`searchPStages_present`); suppression stays out until a proof that it preserves coverage and every published presence claim.
- **D25.** Add: with solver work, the credit rides in the frontier nodes, so only the node budget needs splitting between workers (part 2).

## 5. Open

- No agreement theorem between `parP` and `searchP` (step C4's P5 analogue): the theorems above are each proved directly. Where both are exhaustive they cover the same solutions, by Q2 and P2.
- Parallel rounds inside `searchPStages` (one schedule of rounds with a fork depth) are not built; the pieces compose.
- The credit policy of step C3b (`b6_starved`) shows again under rounds: a schedule whose credit grows reaches the witnessed round, but one stage later.
