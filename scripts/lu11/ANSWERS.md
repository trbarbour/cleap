# Answers: two alternatives at once

**The five predictions.**

| Question | Answer | The words that say it |
| --- | --- | --- |
| 1. The nearest size to 8 | 6 and 10, both 2 away | `exactly 2 more`, `exactly 2 less` |
| 2. The nearest for the count 3 | 18 | `for the result 3` |
| 3. A way that Lean can't read | a plan of the other way is found. "No result" isn't said by the search | `by alternative 1 of 2`, and `alternative 2 of 2 is open` |
| 4. Does the reason for 5 exclude 4 and 6? | no, although both are impossible | `This evidence says nothing about any other number` |
| 5. Is there a plan for 168 hours? | the line doesn't say. Asked by itself, there is one | `is needed`, and `whether that is enough is undecided` |

**1. 10 for the count 2, and no size for the count 5.**

```sh
cat >> "$work/Boxes.lean" <<'LEAN'
#logic_neg_find (changing := size) boxes.reply (Request.value (boxes.input 8) (.ofNat 2)) runBoxes
#logic_neg_find (changing := size) boxes.reply (Request.value (boxes.input 8) (.ofNat 5)) runBoxes
#logic_neg_find boxes.reply (Request.value (boxes.input 10) (.ofNat 2)) runBoxes
LEAN
lake env lean "$work/Boxes.lean"
```

```text
size, for the result 2: exactly 2 more is enough (10), by alternative 2 of 2
```

```text
size, for the result 5: no number helps while the other inputs stay as they are
```

```text
has a result: 2, by alternative 2 of 2, with x = 1
```

12 things give the count 2 as well, with two small boxes. The line names the nearest size only. Downwards nothing gives a 2, so the line has no part about "less".

**2. The table says it.** The search can't: it has no evidence about the offer. But the query's table has rules that only look at the guards, and no number of boxes of 10 holds 8 things.

```sh
cat >> "$work/Boxes.lean" <<'LEAN'
#logic_neg_find offer.replyAny (Request.any (offer.input 8)) runOffer
LEAN
lake env lean "$work/Boxes.lean"
```

```text
undecided by the fast search:
```

```text
asked the query's table, as `#logic_neg_show` does, since not every alternative is decided:
certified: no result at this input, by the rule letFree
```

This no is as good as any other. Read what comes after `asked the query's table`.

**3. With `paid` as a number of its own** the second way is a plain list of rules:

```sh
cat >> "$work/Boxes.lean" <<'LEAN'
@[logic] def plain : N :=
  let size : N := free; let x : N := free; let paid : N := free
  atom!(1 ≤ x) &> ((atom!(6 * x = size) &> atom!(x ≤ 3) &> x) <|> (atom!(10 * x = size) &> atom!(x ≤ 4) &> atom!(x ≤ 2 * paid) &> atom!(2 * paid ≤ x + 1) &> paid))

#logic_graph plain public size
#logic_neg_table plain rules [guardAtom, letFree, guardsClash, alternatives]
def runPlain : RunReport plain.ctx plain.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

#logic_neg_find plain.replyAny (Request.any (plain.input 20)) runPlain
#logic_neg_find (changing := size) plain.replyAny (Request.any (plain.input 25)) runPlain
LEAN
lake env lean "$work/Boxes.lean"
```

```text
has a result: 1, by alternative 2 of 2, with x = 2 and paid = 1
```

```text
size: exactly 5 more is enough (30), by alternative 2 of 2; exactly 5 less is enough (20), by alternative 2 of 2
```

`plain` is another query. Lean's proof is about `plain`, and that it means the same as `offer` is your own claim.

**4. Yes, 4 is excluded, and again nothing is said about any other number.** The shelf excludes 4 and more, the factory 4 and less. 3 is possible: the shelf has it.

```sh
cat >> "$work/Order.lean" <<'LEAN'
#logic_neg_show (explaining) order.reply (Request.value (order.input (shelf := 3) (lot := 7)) (.ofNat 4)) runOrder
#logic_neg_find order.reply (Request.value (order.input (shelf := 3) (lot := 7)) (.ofNat 3)) runOrder
LEAN
lake env lean "$work/Order.lean"
```

```text
how much is excluded: 4 is no result. This evidence says nothing about any other number
alternative 1 of 2: none is 4 or more, by guard 1:
```

```text
has a result: 3, by alternative 1 of 2, with n = 3
```
