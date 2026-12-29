# Plan a desk with CLeaP: something to try in half an hour

You describe who can work when, and Lean tells you whether there is a plan. If there isn't, it names the rules that conflict. No Lean knowledge is needed beyond copying a file and changing numbers.

**We'd like to know where it is hard.** Please write down each place where you stop, what you typed, and what came back.

<!-- set-up -->
## Set up

You need git and Lean 4.36.0. [The first session](../../doc/GETTING-STARTED.md) says how to get it. The first build takes about five minutes on four cores.

```sh
git clone https://github.com/trbarbour/cleap
cd cleap
lake build Cleap.Bridge.NegFind Cleap.Bridge.GraphGenPair Cleap.Bridge.NegTableGen
```

```sh
work=$(mktemp -d scripts/PracticeXXXXXXXX)
echo "$work"
```

<!-- section -->
## A plan

Ada and Ben cover a desk. Monday needs 5 hours and Tuesday 4. Ada works at most `adaDay` hours on either day, and Ben has his own cap for each day. Who could work when?

```sh
lake build Cleap.Bridge.NegFind
cat > "$work/Desk.lean" <<'LEAN'
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Bridge.NegFind

open Cleap.Std (N)
open Cleap.Bridge.NegTable

namespace Desk

@[logic] def desk : N :=
  let adaDay : N := free; let benMon : N := free; let benTue : N := free
  let aMon : N := free; let aTue : N := free; let bMon : N := free; let bTue : N := free
  let total : N := free
  atom!(aMon ≤ adaDay) &> atom!(aTue ≤ adaDay) &> atom!(bMon ≤ benMon) &> atom!(bTue ≤ benTue) &>
  atom!(5 ≤ aMon + bMon) &> atom!(4 ≤ aTue + bTue) &>
  atom!(aMon + aTue = total) &> total

#logic_graph desk public adaDay benMon benTue
#logic_neg_table desk rules [guardAtom, letFree]
def run : RunReport desk.ctx desk.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

#logic_neg_find desk.replyAny (Request.any (desk.input (adaDay := 4) (benMon := 4) (benTue := 2))) run
LEAN
lake env lean "$work/Desk.lean"
```

- Each `free` is an unknown number. `atom!(…)` is a rule that has to hold, and `&>` joins the rules. The last word, `total`, is the result: Ada's hours in all.
- `public` names the three numbers that you give. The others are for Lean to find.

Look past the messages about generated declarations. The answer is at the end. It is a whole plan:

```text
has a result: 3, with aMon = 1, aTue = 2, bMon = 4, bTue = 2 and total = 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
```

## An impossible day

Ben is away on Monday, so `benMon` is 0. Add the question and run the file again:

```sh
cat >> "$work/Desk.lean" <<'LEAN'
#logic_neg_find desk.replyAny (Request.any (desk.input (adaDay := 4) (benMon := 0) (benTue := 2))) run
LEAN
lake env lean "$work/Desk.lean"
```

```text
no result at this input, since these can't hold together:
  guard 1: aMon ≤ 4
  guard 3: bMon ≤ 0
  guard 5: 5 ≤ aMon + bMon
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
```

Ada has at most 4 hours, Ben none, and Monday needs 5. Tuesday isn't mentioned, because it isn't the problem.

## Seven hours for Ada, or nine?

Ben is back. Can Ada work 7 hours in all? And 9? `Request.value` asks about one result:

```sh
cat >> "$work/Desk.lean" <<'LEAN'
#logic_neg_find desk.reply (Request.value (desk.input (adaDay := 4) (benMon := 4) (benTue := 2)) (.ofNat 7)) run
#logic_neg_find desk.reply (Request.value (desk.input (adaDay := 4) (benMon := 4) (benTue := 2)) (.ofNat 9)) run
LEAN
lake env lean "$work/Desk.lean"
```

```text
has a result: 7, with aMon = 4, aTue = 3, bMon = 1, bTue = 1 and total = 7
```

```text
this value is excluded, since these can't hold together:
  guard 1: aMon ≤ 4
  guard 2: aTue ≤ 4
  guard 7: total ≤ aMon + aTue
  the requested value: 9 ≤ total
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
```

You can ask about Ada's hours because the rule `atom!(aMon + aTue = total)` names them and `total` is the result. For Ben's Monday, write another query that ends in `bMon`.

## Three ways to say no

Now ask the older command the same question about 9 hours:

```sh
cat >> "$work/Desk.lean" <<'LEAN'
#logic_neg_show desk.reply (Request.value (desk.input (adaDay := 4) (benMon := 4) (benTue := 2)) (.ofNat 9)) run
LEAN
lake env lean "$work/Desk.lean"
```

```text
unanswered: no rule of the table applies (the checker is exact for the table at this input)
```

| Reply | What it means |
| --- | --- |
| `no result at this input` | Proved: with these numbers there is **no plan at all**. |
| `this value is excluded` | Proved: no plan has **this** total. Others may exist, as 7 shows. |
| `unanswered`, `undecided` | **Open.** Nothing is proved either way. Here the list `rules [guardAtom, letFree]` has no rule for this question. |

Never read an open reply as a no.

## Brackets around a choice

One more wish for Monday: Ada works at least 2 hours, **or** Ben at least 4. `<|>` is "or". The two queries below differ only in their last line. Ben is away on Monday again, so neither should have a plan.

```sh
cat > "$work/Choice.lean" <<'LEAN'
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Bridge.NegFind

open Cleap.Std (N)
open Cleap.Bridge.NegTable

namespace Choice

@[logic] def loose : N :=
  let adaDay : N := free; let benMon : N := free
  let aMon : N := free; let bMon : N := free
  atom!(aMon ≤ adaDay) &> atom!(bMon ≤ benMon) &> atom!(5 ≤ aMon + bMon) &>
  atom!(2 ≤ aMon) &> aMon <|> atom!(4 ≤ bMon) &> aMon

@[logic] def tight : N :=
  let adaDay : N := free; let benMon : N := free
  let aMon : N := free; let bMon : N := free
  atom!(aMon ≤ adaDay) &> atom!(bMon ≤ benMon) &> atom!(5 ≤ aMon + bMon) &>
  ((atom!(2 ≤ aMon) &> aMon) <|> (atom!(4 ≤ bMon) &> aMon))

#logic_graph loose public adaDay benMon
#logic_neg_table loose rules [guardAtom, letFree, guardsClash, alternatives]
def runLoose : RunReport loose.ctx loose.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

#logic_graph tight public adaDay benMon
#logic_neg_table tight rules [guardAtom, letFree, guardsClash, alternatives]
def runTight : RunReport tight.ctx tight.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

#logic_neg_find loose.replyAny (Request.any (loose.input (adaDay := 4) (benMon := 0))) runLoose
#logic_neg_find tight.replyAny (Request.any (tight.input (adaDay := 4) (benMon := 0))) runTight
LEAN
lake env lean "$work/Choice.lean"
```

Lean warns you about `loose`:

```text
these guards hold only for the alternative on the left of this `<|>`: `atom!(aMon ≤ adaDay)`, `atom!(bMon ≤ benMon)`, `atom!(5 ≤ aMon + bMon)`, `atom!(2 ≤ aMon)`
`<|>` binds more loosely than `&>`, so `g &> x <|> y` means `(g &> x) <|> y`.
```

And its answer is a plan with 4 hours for Ben on the day he is away:

```text
has a result: 0, by alternative 2 of 2, with aMon = 0 and bMon = 4
```

**`&>` holds its neighbours together more tightly than `<|>`.** So the caps in `loose` count for the left alternative only, and the answer fits what is written, not what was meant. With the brackets of `tight` they count for both, and Lean gives a reason for each:

```text
no result at this input, since no alternative has one:
alternative 1 of 2, since these can't hold together:
  guard 1: aMon ≤ 4
  guard 2: bMon ≤ 0
  guard 3: 5 ≤ aMon + bMon
alternative 2 of 2, since these can't hold together:
  guard 1: aMon ≤ 4
  guard 2: bMon ≤ 0
  guard 3: 5 ≤ aMon + bMon
```

The alternatives are counted from the left.

## Good to know

- There is no minus: move the term to the other side. A product needs a numeral, such as `atom!(3 * aMon + 2 * bMon ≤ 14)`.
- Write `atom!` around every rule. Without it Lean says that it can't find `HAdd N N`.
- A definition of your own around `desk.replyAny` has to be a `noncomputable def`.

## Your turn

A club sells tickets for a show: 5 coins for an adult, 3 for a child. The hall has `seats` seats. The club needs at least `coins` coins. At least 4 children have to come. The result is the number of tickets.

1. With 10 seats, can the club take 40 coins?
2. With 10 seats, can it take 43? If not, which rules conflict?
3. Can it take 35 coins with exactly 8 tickets? And with 9?
4. One of your replies says no to one value, and another says no to everything. Which is which?

Write `$work/Tickets.lean` yourself, beginning with the same six lines as `Desk.lean`. When you have an answer, compare it with [the answers](ANSWERS.md).
