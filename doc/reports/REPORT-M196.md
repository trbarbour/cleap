# Report M196: what one round of the finder guarantees

Brief: `doc/TASK-LEAN-AFTER-1440.md`, M196. Base: main 9af8c368 (#1504). Proofs: `Cleap/Bridge/M196Round.lean`, checked examples: `Cleap/Tests/M196Tests.lean`.

## Result

Step M187 was about a sum without a limit on the size of its numbers. `#logic_neg_find` has such limits. **Now the same is proved of the command's own search**:

> `Room.command`: divide each guard by the common divisor of its coefficients and round its constant up. If no fractions of 0 or more satisfy these divided guards, and the request has room, then the command's search says "no result". Its first round finds the contradiction.

"Has room" can be checked before the search (`Room.check`). With the command's limits as they are, this is enough (`command_room`):

- unknowns and guards are **ten together at most**, and
- the absolute numbers of each guard have a sum **below 2^46**.

The proofs use `propext` and `Quot.sound` only. No limit, command or trusted rule changes.

## 1. Which problem in fractions

The one of the **divided** guards, not of the guards as they were written.

| | whole numbers | fractions |
| --- | --- | --- |
| before and after the division | the same solutions (`M174Divide.sol_tight`) | the divided guards allow no more (`side_tight`), and may allow less |
| a contradiction before | | stays one after (`against_tight`) |
| a contradiction after | none satisfy the guards as written (`against_none`) | may be none before: `half_gap` |

So for `2x ≤ 1`, `1 ≤ 2x` a half satisfies the guards as written, and nothing satisfies `x ≤ 0`, `1 ≤ x`.

## 2. What one round does

A search that may take one round only says "no" **if and only if** no fractions of 0 or more satisfy the rows that it gets, where there is room (`Room.one`). "Only if" holds under all limits (`one_against`): the other parts of a round, which look for bounds
and for points, never say no.

| premise of `Room` | what it excludes | without it |
| --- | --- | --- |
| each guard has a coefficient for each unknown | a sum that the check refuses | `narrow`: no answer. The command's reader always writes full rows |
| the numbers of each guard have a sum below 2^b, with b = (table bits - 1) / (2 (unknowns + 1)), and b is 2 or more | a refused table or step | `long_stopped`: no answer |
| the last sum may have as many bits as the tables | a refused last sum | `last_stopped`: no answer |
| at least 2^(unknowns + guards) - 1 steps | the end of the steps | `no_steps`: no answer |
| at least one round | | `no_rounds`: no answer |

- The steps are step M187's theorem. The size of the tables is step M113's look, from step M95's bound. New are the last sum and its check: **they need no more bits than a step on a table** (`need_last`), so the command, which allows both 1,024, needs no premise of its own for them.
- The limits on facts, divisions and lines don't appear. They act only after the first round's steps.
- **The first limit beside the steps is the size of a table.** `long_stopped` has two unknowns and two guards with coefficients of about 600 bits. It is contradictory in fractions, the first step would need 1,203 bits of 1,024, and the command's search has no answer.
- The condition suffices and isn't needed: `room_enough` has numbers of 200 bits, more than the condition allows, and gets its answer.

## 3. The examples of the brief

| example | guards as written, in fractions | divided | who finds it |
| --- | --- | --- | --- |
| ordinary: `x + y ≤ 3`, `4 ≤ x + y` | contradictory | the same | the first round (`full_no`, without running the search) |
| half-integer equality: `2x = 1` | a half | contradictory | the first round, because of the division (`half_no`); without it no single round, under any limits (`half_once`) |
| half-integer equality over two guards: `x = y`, `x + y = 1` | two halves | the same, nothing to divide | **not the first round** (`parity_later`); a later one does, with a division of a derived row |
| narrow gap: `2000a + 1 ≤ 2000t ≤ 2000a + 1999` | satisfiable | contradictory | the first round (`gap_no`) |
| narrow row: `1 ≤ 0` without its coefficient | contradictory | the same | nobody (`narrow`) |

## 4. How far the condition reaches

`scripts/m196/Reach.lean` took 610 requests of step M135's kinds (seed 1961). These are made up, not users' requests.

- The command's search says no to 297. **For 282 of them the first round is enough.** 88 of these have room, so there the reply was certain beforehand.
- 147 of the 610 have room. None of the kinds with many guards has: there 2^(unknowns + guards) is above the command's 2,000 steps, although the search takes far fewer (step M187 saw 23 at most).

## 5. What isn't shown

- **First unmet obligation**: a contradiction in whole numbers that is none in fractions after the division, such as `parity`. It needs a later round with a derived row that is divided. The first missing lemma is that a round's search for the bounds of the unknowns, `Tab.bound`, ends: its
  steps are chosen by a ratio, so step M187's induction doesn't apply to it as it is.
- A number of steps below 2^(unknowns + guards) - 1 for guards of a useful form. That is what limits `Room` in practice, not the size of the numbers.
- The derivation in the reply is written for the guards as they are (`M174Divide.lift`), and the kernel checks it on the query. This theorem says that the search says no. It doesn't say that this check accepts, nor how much time the command has.

No default needs to change, and there is nothing to decide.
