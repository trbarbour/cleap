# Two alternatives at once: a first session

Fifteen minutes with boxes, an order and a desk. In each query there are two ways to do it, and you predict what Lean says when they have to be put together. You need no other session first: the files here are whole.

**Please write down your guesses before you run anything.** Your wrong guesses are the most useful part. [The readers' log](../lu7/READERS.md) says what to note.

<!-- set-up -->
## Set up

You need git and Lean 4.36.0. [The first session](../../doc/GETTING-STARTED.md) says how to get it, also on NixOS. If you did a desk session before, update its checkout with `git pull`, build again, and use your `$work`.

```sh
git clone https://github.com/trbarbour/cleap
cd cleap
lake build Cleap.Bridge.NegFind Cleap.Bridge.GraphGenPair Cleap.Bridge.NegTableGen
```

```sh
work=$(mktemp -d scripts/PracticeXXXXXXXX)
echo "$work"
```

Do you want to work without a network later? [The checklist](../lu8/OFFLINE.md) prepares what this page needs too.

<!-- section -->
## Predict first

**Boxes.** You pack `size` things into boxes that have to be full. Either boxes of 6, at most three. Or boxes of 10, at most two, and each of these counts double. The result is the count: 1, 2 or 3 for the small boxes, 2 or 4 for the large ones.

**An order.** From the shelf you get up to `shelf` pieces. From the factory you get `lot` pieces or more. The result is the number of pieces.

**The desk.** At least `hours` hours, and a grant that has to be spent **to the last euro**. Either own people come: Ada for 4 hours and 95 euros a shift, Ben for 6 hours and 130 euros. Or an agency comes, for 8 hours and 250 euros a day. The result is the number of shifts or days.

"I don't know" is fine.

1. 8 things don't fill any boxes. What is the nearest size that does?
2. The count has to be 3. What is the nearest size now?
3. In another query the second way is written so that Lean can't read it. The first way has a plan. Does Lean find it? And if the first way has none, does Lean say "no result"?
4. The shelf has 3 pieces, the factory starts at 7. You want 5, and that is impossible. Does the reason also exclude 4 and 6?
5. The desk has no plan for 175 hours and 3765 euros. Suppose Lean says that at least 7 hours less are needed. Is there a plan for 168 hours then?

## One number, or any number

```sh
cat > "$work/Boxes.lean" <<'LEAN'
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Bridge.NegFind

open Cleap.Std
open Cleap.Bridge.NegTable

namespace Together

@[logic] def boxes : N :=
  let size : N := free; let x : N := free
  atom!(1 ≤ x) &> ((atom!(6 * x = size) &> atom!(x ≤ 3) &> x) <|> (atom!(10 * x = size) &> atom!(x ≤ 2) &> add x x))

#logic_graph boxes public size
#logic_neg_table boxes rules [guardAtom, letFree, guardsClash, alternatives]
def runBoxes : RunReport boxes.ctx boxes.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

#logic_neg_find (changing := size) boxes.replyAny (Request.any (boxes.input 8)) runBoxes
#logic_neg_find (changing := size) boxes.reply (Request.value (boxes.input 8) (.ofNat 3)) runBoxes
LEAN
lake env lean "$work/Boxes.lean"
```

`<|>` is "or". `Request.any` asks for any result, and `Request.value … (.ofNat 3)` for the result 3. Look past the messages about generated declarations. Each of the two answers has a reason for each alternative, and then a line about the size:

```text
size: exactly 2 more is enough (10), by alternative 2 of 2; exactly 2 less is enough (6), by alternative 1 of 2
```

```text
size, for the result 3: exactly 10 more is enough (18), by alternative 1 of 2
```

**The nearest size depends on what you ask for.** 6 and 10 fill boxes, but neither gives the count 3. The second line says `for the result 3`, so that you can't mix them up. "Exactly" holds for both ways: no size from 9 to 17 gives a 3, neither with small boxes nor with large ones.

**Check a proposal by asking again.** Put the new size in, and leave `(changing := size)` out:

```sh
cat >> "$work/Boxes.lean" <<'LEAN'
#logic_neg_find boxes.reply (Request.value (boxes.input 18) (.ofNat 3)) runBoxes
#logic_neg_find boxes.reply (Request.value (boxes.input 10) (.ofNat 3)) runBoxes
LEAN
lake env lean "$work/Boxes.lean"
```

```text
has a result: 3, by alternative 1 of 2, with x = 3
```

```text
this value is excluded, since no alternative has it:
alternative 1 of 2, since these can't hold together:
  guard 2: 6·x ≤ 10
  guard 2: 10 ≤ 6·x
alternative 2 of 2, since these can't hold together:
  guard 2: 10·x ≤ 10
  the requested value: 3 ≤ 2·x
```

## One way that Lean can't read

Now there is an offer: up to four boxes of 10, and every second one is free. The result is the number of boxes that you pay for. It is written as a function that calls itself: `half` takes two boxes away, counts one, and goes on with the rest. Lean doesn't look into such a function.

```sh
cat >> "$work/Boxes.lean" <<'LEAN'
@[logic] def half : N → N
  | .zero => .zero
  | .succ .zero => .succ .zero
  | .succ (.succ rest) => .succ (half rest)

@[logic] def offer : N :=
  let size : N := free; let x : N := free
  atom!(1 ≤ x) &> ((atom!(6 * x = size) &> atom!(x ≤ 3) &> x) <|> (atom!(10 * x = size) &> atom!(x ≤ 4) &> half x))

#logic_graph offer public size
#logic_neg_table offer rules [guardAtom, letFree, guardsClash, alternatives]
def runOffer : RunReport offer.ctx offer.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

#logic_neg_find offer.replyAny (Request.any (offer.input 12)) runOffer
#logic_neg_find offer.replyAny (Request.any (offer.input 20)) runOffer
LEAN
lake env lean "$work/Boxes.lean"
```

```text
has a result: 2, by alternative 1 of 2, with x = 2
```

```text
undecided by the fast search:
alternative 1 of 2 has no result, since these can't hold together (checked by the kernel):
  guard 2: 6·x ≤ 20
  guard 2: 20 ≤ 6·x
alternative 2 of 2 is open, since it isn't a plain list of guards with a sum as its result
asked the query's table, as `#logic_neg_show` does, since not every alternative is decided:
unanswered
```

**A yes needs one way, a no needs both.** For 12 things the small boxes are enough, whatever the offer says. For 20 they have no plan, but Lean doesn't know about the offer, so it doesn't say "no result". It is right not to: two boxes of 10 are full, and you pay for one.

## What two ways exclude together

```sh
cat > "$work/Order.lean" <<'LEAN'
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Bridge.NegFind

open Cleap.Std
open Cleap.Bridge.NegTable

namespace Together

@[logic] def order : N :=
  let shelf : N := free; let lot : N := free; let n : N := free
  (atom!(n ≤ shelf) &> n) <|> (atom!(lot ≤ n) &> n)

#logic_graph order public shelf lot
#logic_neg_table order rules [guardAtom, letFree, valueGuard, guardsClash, alternatives]
def runOrder : RunReport order.ctx order.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

#logic_neg_show (explaining) order.reply (Request.value (order.input (shelf := 3) (lot := 7)) (.ofNat 5)) runOrder
LEAN
lake env lean "$work/Order.lean"
```

`#logic_neg_show` asks the query's table, and `(explaining)` adds how much its evidence excludes:

```text
how much is excluded: 5 is no result. This evidence says nothing about any other number
alternative 1 of 2: none is 5 or more, by guard 1:
  guard 1: n ≤ 3
  in 2 cases:
    if n ≤ 4: none is 5 or more
    if n ≥ 5: no result, by guard 1
alternative 2 of 2: none is 5 or less, by guard 1 (guard 2 of the query):
  guard 1: 7 ≤ n
  in 2 cases:
    if n ≤ 6: no result, by guard 1
    if n ≥ 7: none is 5 or less
```

The shelf excludes 5 and more. The factory excludes 5 and less. **Only what both exclude is excluded, and that is 5 alone.** 4 and 6 are impossible too, but this evidence doesn't say so. Each needs a question of its own.

Which input would you change, and by how much?

```sh
cat >> "$work/Order.lean" <<'LEAN'
#logic_neg_find (changing := shelf) order.reply (Request.value (order.input (shelf := 3) (lot := 7)) (.ofNat 5)) runOrder
#logic_neg_find (changing := lot) order.reply (Request.value (order.input (shelf := 3) (lot := 7)) (.ofNat 5)) runOrder
LEAN
lake env lean "$work/Order.lean"
```

```text
shelf, for the result 5: exactly 2 more is enough (5), by alternative 1 of 2
```

```text
lot, for the result 5: exactly 2 less is enough (5), by alternative 2 of 2
```

## One direction stays open

```sh
cat > "$work/Desk.lean" <<'LEAN'
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Bridge.NegFind

open Cleap.Std
open Cleap.Bridge.NegTable

namespace Together

@[logic] def desk : N :=
  let hours : N := free; let grant : N := free
  let ada : N := free; let ben : N := free; let agency : N := free
  atom!(hours ≤ 4 * ada + 6 * ben + 8 * agency) &> atom!(95 * ada + 130 * ben + 250 * agency = grant) &>
  ((atom!(agency ≤ 0) &> add ada ben) <|> (atom!(ada + ben ≤ 0) &> agency))

#logic_graph desk public hours grant
#logic_neg_table desk rules [guardAtom, letFree, guardsClash, alternatives]
def runDesk : RunReport desk.ctx desk.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

#logic_neg_find (changing := hours) desk.replyAny (Request.any (desk.input (hours := 175) (grant := 3765))) runDesk
LEAN
lake env lean "$work/Desk.lean"
```

```text
no result at this input, since no alternative has one:
```

```text
hours: at least 7 less is needed (168), and whether that is enough is undecided, since alternative 1 of 2 is open from 168 down to 0 (asked down to 161, the first search reached its limits (1000 divisions; 8 rounds), and the second one reached its limits (500 steps; 300 divisions; 40 facts); beyond 161 it wasn't asked)
```

The two directions are separate:

- **More: settled.** The line has no part about "more", because no larger number of hours helps.
- **Less: open.** 169 to 174 hours don't work. About 168 and below Lean says nothing, and the brackets say what stopped it.

**"Needed" isn't "enough".** So ask for 168 by itself:

```sh
cat >> "$work/Desk.lean" <<'LEAN'
#logic_neg_find desk.replyAny (Request.any (desk.input (hours := 168) (grant := 3765))) runDesk
LEAN
lake env lean "$work/Desk.lean"
```

```text
has a result: 33, by alternative 1 of 2, with ada = 15, ben = 18 and agency = 0
```

Now it is settled: 7 hours less is the nearest change. The line gave one half of that, and your question the other.

## Your turn

1. For the count 2, which size is the nearest to 8? And for the count 5? Predict both, then ask, and check a proposal by asking again.
2. Ask the offer for 8 things. One way is still unread. Why can Lean say no this time, and who says it?
3. Write the offer so that Lean can read it. *Hint: let `paid` be a number of its own, with the rules `x ≤ 2 * paid` and `2 * paid ≤ x + 1`.* Then ask for 20 again, and how `size` has to change for 25.
4. Is 4 excluded by the order's table for the same inputs, and what is said about 3 then?
5. Look at your five predictions again. Which were wrong, and which word in the reply would have told you?

When you have an answer, compare it with [the answers](ANSWERS.md).
