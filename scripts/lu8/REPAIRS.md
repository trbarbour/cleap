# A short exercise: a repair that is exact, and one that is left open

Ten minutes, after [the second desk session](../lu7/TRY.md) or [the tutorial](../../doc/TUTORIAL.md#ask-how-much-is-missing). Use the shell and the scratch directory `$work` from there.

A group goes on a trip. A small bus has 49 seats and a large one 57. `empty` is the number of seats that may stay empty.

```sh
cat > "$work/Buses.lean" <<'LEAN'
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Bridge.NegFind

open Cleap.Std
open Cleap.Bridge.NegTable

namespace Buses

@[logic] def trip : N :=
  let people : N := free; let empty : N := free
  let small : N := free; let large : N := free
  atom!(people ≤ 49 * small + 57 * large) &> atom!(49 * small + 57 * large ≤ people + empty) &>
  add small large

#logic_graph trip public people empty
#logic_neg_table trip rules [guardAtom, letFree]
def run : RunReport trip.ctx trip.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

#logic_neg_find (changing := empty) trip.replyAny (Request.any (trip.input (people := 200) (empty := 0))) run
#logic_neg_find (changing := people) trip.replyAny (Request.any (trip.input (people := 200) (empty := 0))) run
LEAN
lake env lean "$work/Buses.lean"
```

200 people don't fill any buses to the last seat. What would have to change?

```text
empty: exactly 4 more is enough (4)
```

```text
people: exactly 4 more is enough (204); exactly 4 less is enough (196)
```

**1. Before you ask Lean:** the reply says that 204 people fill the buses. Does it say anything about 203? About 205? Write down what you think, then ask for both:

```sh
cat >> "$work/Buses.lean" <<'LEAN'
#logic_neg_find trip.replyAny (Request.any (trip.input (people := 203) (empty := 0))) run
#logic_neg_find trip.replyAny (Request.any (trip.input (people := 205) (empty := 0))) run
LEAN
lake env lean "$work/Buses.lean"
```

**2.** Now a crowd of 2687. Ask for the crowd itself, and for how it has to change:

```sh
cat >> "$work/Buses.lean" <<'LEAN'
#logic_neg_find (changing := people) trip.replyAny (Request.any (trip.input (people := 2687) (empty := 0))) run
LEAN
lake env lean "$work/Buses.lean"
```

This reply has two parts. Which one is proved, and which one is open? Can you still find out whether one person more or one less would do?

## Answers

**1.** 203 is settled by the first reply: "exactly 4 more" says that 201, 202 and 203 don't work either. **205 isn't.** The reply is about the nearest number only. Neither of them works:

```text
no result at this input, since these can't hold together:
  guard 1: 203 ≤ 49·small + 57·large
```

```text
no result at this input, since these can't hold together:
  guard 1: 205 ≤ 49·small + 57·large
```

**2.** It is proved that 2687 people don't fill the buses. How the number has to change is open:

```text
no result at this input, since these can't hold together:
  guard 1: 2687 ≤ 49·small + 57·large
  guard 2: 49·small + 57·large ≤ 2687
people: 49 more is enough (2736); whether a smaller change is enough is undecided, since it is open from 2688 up to 2735 (asked about 2687 alone, the first search reached its limits (1000 divisions; 8 rounds), and the second one reached its limits (300 divisions; 8 rounds)); 2687 less is enough (0); whether a smaller change is enough is undecided, since it is open from 2686 down to 1 (asked about 2687 alone, the first search reached its limits (1000 divisions; 8 rounds), and the second one reached its limits (300 divisions; 8 rounds))
```

So 2736 people would do, and so would none. **The line also names the numbers that are still open**: 2688 to 2735, and 2686 down to 1. In brackets it says how far they were asked, and what stopped both searches. "Undecided" isn't "no number helps". Ask for the neighbours one by one, and both work:

```sh
cat >> "$work/Buses.lean" <<'LEAN'
#logic_neg_find trip.replyAny (Request.any (trip.input (people := 2688) (empty := 0))) run
#logic_neg_find trip.replyAny (Request.any (trip.input (people := 2686) (empty := 0))) run
LEAN
lake env lean "$work/Buses.lean"
```

```text
has a result: 48, with small = 6 and large = 42
```

```text
has a result: 54, with small = 49 and large = 5
```

| The line says | It is proved that | It says nothing about |
| --- | --- | --- |
| `exactly 4 more is enough (204)` | 204 works, and nothing from 200 to 203 | 205 and beyond |
| `no number helps while the other inputs stay as they are` | no other number of this input works | changing two inputs together |
| `at least 7 more is needed (59), and whether that is enough is undecided` | nothing below 59 works | 59 itself, and beyond |
| `49 more is enough (2736); whether a smaller change is enough is undecided`, and `open from 2688 up to 2735` | 2736 works | 2688 to 2735, and everything beyond 2736 |
