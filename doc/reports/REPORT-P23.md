# Report: step P23 (key proofs through a guard inside a side of a choice)

22 December 2026 · brief: `doc/TASK-P23.md` · design: `doc/DESIGN.md` D34, D43 · code: `Cleap/Meta/Keys.lean` (`choice2_keys_sides`, `keysSidesWalk`), `Cleap/Meta/MonoTac.lean` (`ruleClose`) · tests: `Cleap/Bridge/P23Tests.lean` · trace: `doc/trace/P23.md`

**Both parts are delivered.** `maxF`, `exchanged`, `max3` and `maxLo` have generated key proofs. With them the four programs can also have the claims `covered` and `correct`, and the claim that every result in their graph is found. No other program's evidence changed.

## 1. Why the walk stopped

The brief asked for this first. The reason is neither the key, the payload nor the frame. It is the **region**, the set of keys that a term may post.

`choice2_keys` gives both sides one region. Under a guard (`g &> (a <|> b)`) the region of the body is still open when the walk reaches the choice. The first side fixes it to the keys of its own guards. The second side's guards have other sites, so their keys are outside, and the walk stops at the second side's atom. A guarded choice at the top of a body was never affected, because there the region is known: everything below the supply.

There was a second cause, which only `max3` showed. To check that two regions are disjoint, the walk splits unions, and each split used up a depth limit of 14. Three sides with two guards each pass that limit.

## 2. The rule

- **`choice2_keys_sides`** gives each side its own region, and the choice their union. The two needn't be disjoint, because only one side is on a path (K3). Each side's premise has that side's decision (K1, K2). It is proved from existing lemmas, so `KicsLean` is unchanged (K4).
- **When it is tried.** `cleap_keys_shared` tries it in a last attempt, after the attempts it made before, and only for a goal with a choice. Every proof found before is found first and stays the same.
- **Shared values.** The last attempt first shares each guarded value that is read more than once. Before, only a value handed to a call was shared, so a choice read by a guard and by the result under it had its keys counted twice.
- **Splitting unions** no longer uses up the depth limit. It is final only where it loses nothing, that is, where no hypothesis is about regions and none is open. Elsewhere a failed split leaves the other rules to try, as before.

## 3. Criteria and tests

| Item | Status | Evidence |
| --- | --- | --- |
| T1 | Done | the four "missing proof" lines are gone from `Audit/pins/keys`, and no other line changed |
| T2 | Done | `#keys_at maxF changed`: "they differ at guard 4, in side 1 of the choice" |
| T3 | Done | `#keys_at maxF exchanged`: "they differ at guard 3, in side 0 of the choice" |
| T4 | Done | `readTwice`, `readTwiceGuarded`, `handedOn`, `aboveAndInside`; also `eight`, with eight guarded sides |
| T5 | Done | `onePath`: the walk refuses it, and `onePath_clash` proves that it has no key consistency; `twoPaths` is accepted |
| Acceptance 1 | Done | axioms `propext` and `Quot.sound` (`P23Tests`) |
| Acceptance 2 | Done | §4 |
| Acceptance 3 | Done | below |

**Claims gained (acceptance 3).** The commands were run on `main` and on this step:

| Command, for each of the four programs | Before | Now |
| --- | --- | --- |
| `#logic_derive_claims` | `certified` and `sound`; `covered` and `correct` missing | all four |
| `#logic_graph_covers` | refused: `keyCons` missing | `coversAt` and `coversAtRead` |

`covered` and `coversAt` have the premises they have for every query: that the schedule's resources grow, and that its solver makes progress along a leaf. The checked-in tests make these claims for `maxF`, and `#logic_graph_covers` for all four.

**The comparison.** Step P20's dump of the whole tree (types, values, proofs, and every attempt with its outcome), without `P23Tests`: 103,543 lines on `main`. The only differences are the two new theorems and the records of each of the four programs. It was repeated at main 518183a, after steps A9, G14 and V24.1 had landed: 108,854 lines, and the same differences only. That second comparison was needed. The first version of the rule had a fault that no program on the earlier `main` showed: the search looked at a region outside the goal's local context, and the exception counted as "not closed". A9's test program `beside` lost its key proof by it, and CI's audit found that. `P23Tests` has a test for it.

## 4. The time of the walk

Every attempt at a key proof was measured in a full build of `main` and in one of this step (both at bde2650, without `P23Tests`), by a temporary change to the generator that isn't checked in.

| | `main` | This step |
| --- | --- | --- |
| Attempts | 2,500 | 2,504 (four new `keyCons`) |
| Work, in thousands of heartbeats | 1,134,862 | 1,122,623 (1.1% less) |
| of that, in attempts that fail | 349,776 | 326,974 |
| Time, all attempts added up | 158 s | 189 s |
| The longest attempt | 1.0 s | 1.3 s |

Heartbeats are Lean's own measure of work and are the ones to compare. The two builds shared the machine with other builds, differently loaded, so the times show only the size. The work fell because a search that fails now stops at the first split that fails. The largest saving is `max3`, whose attempt used to fail. The last attempt adds at most 89 thousand heartbeats to any program that still fails.

## 5. Programs that still have no key proof

From `Audit/pins/keys`, by reason. 112 more entries are queries without a supply, which need none.

| Reason | Entries |
| --- | --- |
| A type without key lemmas (`List.L`, `Ordering.L`, a type of the user's) | 46 |
| A type parameter | 15 |
| A pair with a pair field, or a pair of types without key lemmas | 13 |
| An application of a function parameter or of a bound function | 24 |
| A choice between functions (`Sharing.y9`, three in `V18Lams`) | 4 |
| A callee's match group (`e1p`) | 2 |
| A continuation whose hypothesis is at one frame (fixtures of steps P16 and P17) | 2 |
| The projection of a choice between pairs (`P11Surface.gChoice`) | 1 |
| A guarded value read twice, with no choice (`AtomSurface.sharedAtom`) | 1 |
| A resource limit (a fixture of step P17) | 1 |

The entries include step-test fixtures. None is a guard in a side of a choice.

## 6. Deviations and choices

1. **`MonoTac.lean` was edited**, which the brief doesn't list. The depth limit is there, and `max3` needs the change. The rule itself can't be added from below: the generator must know it wherever a program is lifted.
2. **No generated proof uses a side's decision.** A shared choice is known inside a side through the frame, which holds what the shared value posts on the path at hand. The premises are there because K1 and K2 ask for them. The test `readAgain` needs them, and is written by hand.
3. **The refusal in T3 names the guard by a test command** (`#keys_at`). The kernel says only that a proof has another type.
4. **`sharedAtom` stays without keys.** Sharing a value that is read twice would serve it, but it has no choice, and `P18Tests` uses it as a refused program (proposal 2).

## 7. Rebuild set

`scripts/rebuild-sets.py --touch` on `Keys.lean` and `MonoTac.lean`: 440 of 700 modules after step I14.1 (`Keys.lean` alone: 380).

## 8. Proposals for the design

1. **D34, D43:** record that a choice's sides have a region each, and that they may overlap.
2. **Share a guarded value that is read twice without a choice too.** It means dropping one condition in `evalKeysShared`. `sharedAtom` gains a key proof, and `P18Tests` needs another refused program.
