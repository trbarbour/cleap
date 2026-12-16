# Report: step C3c (rounds and parallel rounds of the pruned search)

16 December 2026 · plan: Fable's design review after step C3b (there is no TASK brief; this report records the plan) · design: `doc/DESIGN.md` D23, D25, D37 · code: `KicsLean/BranchRounds.lean` (new) · tests: `Cleap/Tests/Rounds.lean` (new) · trace: `doc/TRACE.md` §33

> **A run returns the last round's snapshot, and a stream of witnesses.** Each round of `searchP` is self-contained (D23 as amended by the L23 review). `searchPStages` keeps the result of the last round it ran, unchanged, and beside it an append-only stream of every witnessed candidate of every round, tagged with that round's fuel. No candidate is suppressed, deduplicated or compared, so no proof needs candidate equality.

> **An exhaustive round covers every later fuel.** With a monotone branch probe (`LawfulBProbe`, proved for `N.L` and `Bool.L`), a pruned round with no narrowing cut is repeated exactly at every larger fuel (`searchP_stable`), so an exhaustive snapshot covers every solution of the program at its fuel and above (`searchPStages_complete`).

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

pQ = `[propext, Quot.sound]`. Part 2 (parallel rounds) follows in a separate change.

## 2. What was built

- **Stages with credit.** `PStage` has fuel, nodes and credit; `fairPStages base cbase k` doubles all three at each stage (L19: every resource grows).
- **Runs.** `PRounds` holds `last` (a `PSearchResult`), `witnesses : List (Nat × Candidate α)` and per round its stage, nodes and fuel spent. `PRounds.start` uses `Flags.noRun`, so an empty run is not exhaustive. `searchPStages stop` replaces the snapshot after each round, appends the round's witnesses, and with `stop` ends after the first exhaustive round.
- **Stability.** `gbfs_stable` states, for the generic engine, that two visit functions that agree except where the first sets a condition that persists give the same run when the condition is not set. With `LawfulBProbe` the condition is a narrowing cut, giving `searchP_stable`.

## 3. Tests

- B1 over credits 0, 5, 10: unresolved twice, then refuted at the guard; the run stops there (`r_b1`).
- Without `stop`, a round with no credit after an exhaustive one becomes the snapshot: unresolved and not exhaustive. The snapshot is never a mix of rounds (`r_b1_last`).
- B9 over credits 0 and 40: one witness, tagged with fuel 2 (`r_b9`); without `stop` the stream keeps one witness per round (`r_b9_stream`).
- A program whose answer needs fuel 2 (`r_grows`); B6 under `fairPStages`: stage 0 starves the leaves (as `b6_starved`), stage 1 witnesses both values (`r_b6`).
- No stages (`r_nil`); the work account on B6 (`r_b6_spent`).

## 4. Proposals for `doc/DESIGN.md`

Not edited here; for the next design round.

- **D23.** Replace the open sentence "Suppression across rounds waits for a proof …" with: a constrained run returns the snapshot of its last round, self-contained, and an append-only witness stream tagged by fuel; presence claims are about the program at that fuel (`searchPStages_present`); suppression stays out until a proof that it preserves coverage and every published presence claim.
- **D25.** Add: with solver work, the credit rides in the frontier nodes, so only the node budget needs splitting between workers (part 2).

## 5. Open

- Part 2: parallel rounds (`KicsLean/BranchPar.lean`), per Fable's plan.
- The credit policy of step C3b (`b6_starved`) shows again under rounds: a schedule whose credit grows reaches the witnessed round, but one stage later.
