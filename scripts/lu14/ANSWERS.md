# Answers: from an explanation to a repair

| Question | Answer |
| --- | --- |
| 1. Which of 3, 4, 5 and 6 pieces can't be had? | 3 and 4. The guard excludes everything below 5 and nothing from 5 on |
| 2. One bag for 2 apples? | yes, a red one |
| 3. One bag for 2 pears? | yes, a green one |
| 4. One bag for 2 apples and 2 pears? | no. Neither bag has both |

**1. To 3 pears**, 2 fewer. Three red bags are the only way to 6 apples, and they hold 3 pears. 4 pears are still too many:

```sh
cat >> "$work/Repair.lean" <<'LEAN'
#logic_neg_find (changing := pears) bags.reply (Request.value (bags.input 6 5) (.ofNat 3)) runBags
#logic_neg_find bags.reply (Request.value (bags.input 6 3) (.ofNat 3)) runBags
#logic_neg_find bags.reply (Request.value (bags.input 6 4) (.ofNat 3)) runBags
LEAN
lake env lean "$work/Repair.lean"
```

```text
pears, for the result 3: exactly 2 less is enough (3)
```

```text
has a result: 3, with red = 3 and green = 0
```

```text
this value is excluded, since these can't hold together:
  guard 1: 6 ≤ 2·red + green
  guard 2: 4 ≤ red + 2·green
  the requested value: red + green ≤ 3
```

**2. 2 bags are excluded too, and about 4 it says nothing.** Ask about 4 by itself: they are enough.

```sh
cat >> "$work/Repair.lean" <<'LEAN'
#logic_neg_show (explaining) bags.reply (Request.value (bags.input 6 5) (.ofNat 3)) runBags
#logic_neg_find bags.reply (Request.value (bags.input 6 5) (.ofNat 4)) runBags
LEAN
lake env lean "$work/Repair.lean"
```

```text
how much is excluded: no result is 3 or less
by guards 1 and 2 alone:
  guard 1: 6 ≤ 2·red + green
  guard 2: 5 ≤ red + 2·green
```

```text
has a result: 4, with red = 2 and green = 2
```

The pencil agrees: you need 11 pieces, and a bag holds 3.

**3. 7 apples, for example.** Three bags hold 6 apples at most, whatever the pears:

```sh
cat >> "$work/Repair.lean" <<'LEAN'
#logic_neg_show (explaining) bags.reply (Request.value (bags.input 7 5) (.ofNat 3)) runBags
LEAN
lake env lean "$work/Repair.lean"
```

```text
how much is excluded: no result is 3 or less
by guard 1 alone:
  guard 1: 7 ≤ 2·red + green
```

**One guard alone excludes 3 bags, and with them every smaller number.** Then only the apples can repair it: fewer pears don't help.

Was the guess about the 6 apples right? The pears need at least two green bags out of three, and those and a red one hold 4 apples.
