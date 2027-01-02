# From an explanation to a repair

Fifteen minutes. Lean says why a number can't be had. You read the reason, change one input, and check that the change was needed. This goes on from [the nearest change](../lu13/NEAREST.md), but the file here is whole.

**Please write down your guesses before you run anything.** [The short form](../lu12/FEEDBACK.md) has room for them.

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

You buy fruit for a picnic.

**Loose fruit.** You need at least 5 pieces, apples or pears. The result is the number of pieces that you buy.

1. Which of the results 3, 4, 5 and 6 can't be had?

**Fruit in bags.** A red bag holds 2 apples and 1 pear. A green bag holds 1 apple and 2 pears. Fruit may be left over. The result is the number of bags.

2. You need 2 apples and no pears. Is one bag enough?
3. You need 2 pears and no apples. Is one bag enough?
4. You need 2 apples **and** 2 pears. Is one bag enough?

## One guard is the reason

```sh
cat > "$work/Repair.lean" <<'LEAN'
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Bridge.NegFind

open Cleap.Std
open Cleap.Bridge.NegTable

namespace Repair

@[logic] def fruit : N :=
  let need : N := free
  let apples : N := free
  let pears : N := free
  atom!(need ≤ apples + pears) &> add apples pears

#logic_graph fruit public need
#logic_neg_table fruit rules [guardAtom, letFree, outsideImage, fibreCover, guardsClash]
def runFruit : RunReport fruit.ctx fruit.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

#logic_neg_show (explaining) fruit.reply (Request.value (fruit.input 5) (.ofNat 3)) runFruit
LEAN
lake env lean "$work/Repair.lean"
```

After the messages about the query itself comes the answer, and its last lines say how far it goes:

```text
certified: this value is excluded
```

```text
how much is excluded: no result is 3 or less
by guard 1 alone:
  guard 1: 5 ≤ apples + pears
checked by the kernel on the query itself
```

The evidence for 3 excludes 0, 1 and 2 as well. **It says nothing about 4**, which needs a request of its own. Ask about 4 and 5:

```sh
cat >> "$work/Repair.lean" <<'LEAN'
#logic_neg_show (explaining) fruit.reply (Request.value (fruit.input 5) (.ofNat 4)) runFruit
#logic_neg_show (explaining) fruit.reply (Request.value (fruit.input 5) (.ofNat 5)) runFruit
LEAN
lake env lean "$work/Repair.lean"
```

```text
how much is excluded: no result is 4 or less
```

```text
has a result: 5, with apples = 0 and pears = 5
```

## Repair it

You can carry only 3 pieces. So change `need`, and let Lean propose how:

```sh
cat >> "$work/Repair.lean" <<'LEAN'
#logic_neg_find (changing := need) fruit.reply (Request.value (fruit.input 5) (.ofNat 3)) runFruit
LEAN
lake env lean "$work/Repair.lean"
```

```text
need, for the result 3: exactly 2 less is enough (3)
```

Check both halves of that line yourself. 3 has to work, and the nearer 4 must not:

```sh
cat >> "$work/Repair.lean" <<'LEAN'
#logic_neg_find fruit.reply (Request.value (fruit.input 3) (.ofNat 3)) runFruit
#logic_neg_find fruit.reply (Request.value (fruit.input 4) (.ofNat 3)) runFruit
LEAN
lake env lean "$work/Repair.lean"
```

```text
has a result: 3, with apples = 0 and pears = 3
```

```text
this value is excluded, since these can't hold together:
  guard 1: 4 ≤ apples + pears
  the requested value: apples + pears ≤ 3
```

## Two guards are the reason

Now the bags. The inputs `apples` and `pears` say what you need:

```sh
cat >> "$work/Repair.lean" <<'LEAN'

@[logic] def bags : N :=
  let apples : N := free
  let pears : N := free
  let red : N := free
  let green : N := free
  atom!(apples ≤ 2 * red + green) &> atom!(pears ≤ red + 2 * green) &> add red green

#logic_graph bags public apples pears
#logic_neg_table bags rules [guardAtom, letFree, outsideImage, fibreCover, guardsClash]
def runBags : RunReport bags.ctx bags.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

#logic_neg_show (explaining) bags.reply (Request.value (bags.input 2 0) (.ofNat 1)) runBags
#logic_neg_show (explaining) bags.reply (Request.value (bags.input 0 2) (.ofNat 1)) runBags
#logic_neg_show (explaining) bags.reply (Request.value (bags.input 2 2) (.ofNat 1)) runBags
LEAN
lake env lean "$work/Repair.lean"
```

```text
has a result: 1, with red = 1 and green = 0
```

```text
has a result: 1, with red = 0 and green = 1
```

```text
certified: this value is excluded
```

```text
  red = 0 and green = 1: guard 1, apples ≤ 2 * red + green, fails (red from 0 to apples - v - 1)
  red = 1 and green = 0: guard 2, pears ≤ red + 2 * green, fails (red from 2 * v - pears + 1 to v)
```

Each need alone is met by one bag, but not by the same bag. The green bag has too few apples (guard 1), and the red one too few pears (guard 2). **So the reason needs both guards**, and no single one is to blame.

Then Lean says how far that goes, and this time it names two guards:

```text
how much is excluded: no result is 1 or less
by guards 1 and 2 alone:
  guard 1: 2 ≤ 2·red + green
  guard 2: 2 ≤ red + 2·green
```

| With one guard | With two guards |
| --- | --- |
| `by guard 1 alone` | `by guards 1 and 2 alone` |
| The guard excludes the result by itself | Each guard by itself allows the result. Added up they say that 4 pieces have to fit, and a bag holds 3 |
| To repair it, this guard has to change | Changing either need can repair it |

## Repair it again

You need 6 apples and 5 pears, and you can carry 3 bags. **Guess first:** to how many apples do you have to go down?

```sh
cat >> "$work/Repair.lean" <<'LEAN'
#logic_neg_find (changing := apples) bags.reply (Request.value (bags.input 6 5) (.ofNat 3)) runBags
LEAN
lake env lean "$work/Repair.lean"
```

```text
this value is excluded, since these can't hold together:
  guard 1: 6 ≤ 2·red + green
  guard 2: 5 ≤ red + 2·green
  the requested value: red + green ≤ 3
```

```text
apples, for the result 3: exactly 2 less is enough (4)
```

Enter the proposed 4, and then the nearer 5:

```sh
cat >> "$work/Repair.lean" <<'LEAN'
#logic_neg_find bags.reply (Request.value (bags.input 4 5) (.ofNat 3)) runBags
#logic_neg_show (explaining) bags.reply (Request.value (bags.input 5 5) (.ofNat 3)) runBags
LEAN
lake env lean "$work/Repair.lean"
```

```text
has a result: 3, with red = 1 and green = 2
```

```text
  red from 0 to 1 and green from 3 to 2: guard 1, apples ≤ 2 * red + green, fails (red from 0 to apples - v - 1)
  red from 2 to 3 and green from 1 to 0: guard 2, pears ≤ red + 2 * green, fails (red from 2 * v - pears + 1 to v)
```

With 5 apples there are again two guards: with at most one red bag the apples are too few, and with two or three the pears.

## When there is no evidence to explain

A melon weighs 2 kilos and a plum box 1 kilo. You need at least 5 kilos, and the result is the weight. The melons are added twice:

```sh
cat >> "$work/Repair.lean" <<'LEAN'

@[logic] def weight : N :=
  let need : N := free
  let melons : N := free
  let boxes : N := free
  atom!(need ≤ 2 * melons + boxes) &> add melons (add melons boxes)

#logic_graph weight public need
#logic_neg_table weight rules [guardAtom, letFree, outsideImage, fibreCover, guardsClash]
def runWeight : RunReport weight.ctx weight.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

#logic_neg_show (explaining) weight.reply (Request.value (weight.input 5) (.ofNat 3)) runWeight
#logic_neg_show (explaining) weight.reply (Request.value (weight.input 3) (.ofNat 3)) runWeight
LEAN
lake env lean "$work/Repair.lean"
```

```text
unanswered: no rule of the table applies
```

```text
how much is excluded isn't said: the table has no evidence at this request
```

```text
unanswered: no rule of the table applies
```

Both replies are `unanswered`, for 5 kilos and for 3. **That isn't a no**: the table has no rule for a result that has one unknown twice, so there is nothing to explain. Ask the query itself:

```sh
cat >> "$work/Repair.lean" <<'LEAN'
#logic_neg_find weight.reply (Request.value (weight.input 5) (.ofNat 3)) runWeight
#logic_neg_find weight.reply (Request.value (weight.input 3) (.ofNat 3)) runWeight
LEAN
lake env lean "$work/Repair.lean"
```

```text
this value is excluded, since these can't hold together:
  guard 1: 5 ≤ 2·melons + boxes
  the requested value: 2·melons + boxes ≤ 3
```

```text
has a result: 3, with melons = 0 and boxes = 3
```

One was really excluded, and the other has a result.

## Your turn

Guess, and then ask Lean.

1. You keep 6 apples and 3 bags, and change `pears` instead. To how many pears do you go down? Check the nearer number too.
2. You keep 6 apples and 5 pears. Ask `#logic_neg_show (explaining)` about 3 bags. What does its evidence say about 2 bags, and what about 4? What is true of 4?
3. Find needs for which 3 bags are too few because of **one guard alone**. What do the lines from `how much is excluded` on say then?

Compare with [the answers](ANSWERS.md).
