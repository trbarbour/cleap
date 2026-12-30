# A second desk session: totals, one changed rule, and "only one of two days"

You ask for the hours of a whole desk in two ways, change one number and watch the reply change, find a missing bracket, and meet a reply that proves nothing. [The first desk session](../lu6/TRY.md) is a good start but isn't needed: every file here is whole.

**We'd like to know where it is hard.** Please write down each place where you stop, what you typed, and what came back. [The readers' log](READERS.md) says what helps. You don't have to finish.

<!-- set-up -->
## Set up

You need git and Lean 4.36.0. [The first session](../../doc/GETTING-STARTED.md) says how to get it. The first build takes about five minutes on four cores.

```sh
git clone https://github.com/trbarbour/cleap
cd cleap
lake build Cleap.Bridge.NegFind Cleap.Bridge.GraphGenPair Cleap.Bridge.NegTableGen
```

**On NixOS** run `nix-shell scripts/lu7/shell.nix` after `cd cleap`. It fetches the official Lean 4.36.0 (about 600 MB) and git.

```sh
work=$(mktemp -d scripts/PracticeXXXXXXXX)
echo "$work"
```

<!-- section -->
## Two ways to ask for a total

Ada and Ben cover a desk. Monday needs `needMon` hours and Tuesday 4. Ada works at most 4 hours a day, Ben at most 4 on Monday and 2 on Tuesday. How many hours do they work **in all**? You can say it in two ways:

- `named` has an unknown of its own for the total, and a rule that says what it is. The result is `total`.
- `direct` has no such unknown. Its result is the sum itself, written with `add`.

```sh
cat > "$work/Hours.lean" <<'LEAN'
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Bridge.NegFind

open Cleap.Std
open Cleap.Bridge.NegTable

namespace Hours

@[logic] def named : N :=
  let needMon : N := free
  let aMon : N := free; let aTue : N := free; let bMon : N := free; let bTue : N := free
  let total : N := free
  atom!(aMon ≤ 4) &> atom!(aTue ≤ 4) &> atom!(bMon ≤ 4) &> atom!(bTue ≤ 2) &>
  atom!(needMon ≤ aMon + bMon) &> atom!(4 ≤ aTue + bTue) &>
  atom!(aMon + aTue + bMon + bTue = total) &> total

@[logic] def direct : N :=
  let needMon : N := free
  let aMon : N := free; let aTue : N := free; let bMon : N := free; let bTue : N := free
  atom!(aMon ≤ 4) &> atom!(aTue ≤ 4) &> atom!(bMon ≤ 4) &> atom!(bTue ≤ 2) &>
  atom!(needMon ≤ aMon + bMon) &> atom!(4 ≤ aTue + bTue) &>
  add (add aMon aTue) (add bMon bTue)

#logic_graph named public needMon
#logic_neg_table named rules [guardAtom, letFree]
def runNamed : RunReport named.ctx named.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

#logic_graph direct public needMon
#logic_neg_table direct rules [guardAtom, letFree]
def runDirect : RunReport direct.ctx direct.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

#logic_neg_find named.reply (Request.value (named.input (needMon := 5)) (.ofNat 9)) runNamed
#logic_neg_find direct.reply (Request.value (direct.input (needMon := 5)) (.ofNat 9)) runDirect
LEAN
lake env lean "$work/Hours.lean"
```

Each `free` is an unknown number, `atom!(…)` is a rule that has to hold, and `&>` joins them. `public` names the number that you give. `Request.value … (.ofNat 9)` asks: can the result be 9? Look past the messages about generated declarations. The answers are at the end:

```text
has a result: 9, with aMon = 1, aTue = 2, bMon = 4, bTue = 2 and total = 9
```

```text
has a result: 9, with aMon = 1, aTue = 2, bMon = 4 and bTue = 2
```

It is the same plan. `named` also shows the total by its name.

## Change one number

**A plan.** You have just seen one: Monday needs 5 hours, and 9 in all are enough.

**An excluded value.** Now Monday needs 6. Are 9 hours still enough?

```sh
cat >> "$work/Hours.lean" <<'LEAN'
#logic_neg_find named.reply (Request.value (named.input (needMon := 6)) (.ofNat 9)) runNamed
#logic_neg_find direct.reply (Request.value (direct.input (needMon := 6)) (.ofNat 9)) runDirect
LEAN
lake env lean "$work/Hours.lean"
```

```text
this value is excluded, since these can't hold together:
  guard 5: 6 ≤ aMon + bMon
  guard 6: 4 ≤ aTue + bTue
  guard 7: aMon + aTue + bMon + bTue ≤ total
  the requested value: total ≤ 9
```

```text
this value is excluded, since these can't hold together:
  guard 5: 6 ≤ aMon + bMon
  guard 6: 4 ≤ aTue + bTue
  the requested value: aMon + aTue + bMon + bTue ≤ 9
```

No: 6 and 4 make 10. The direct question has a shorter reason, because there is no rule about `total` to go through. This is a no to **9 hours**, not to every plan.

**Any plan.** So is there a plan at all? `Request.any` asks for any result:

```sh
cat >> "$work/Hours.lean" <<'LEAN'
#logic_neg_find named.replyAny (Request.any (named.input (needMon := 6))) runNamed
#logic_neg_find direct.replyAny (Request.any (direct.input (needMon := 6))) runDirect
LEAN
lake env lean "$work/Hours.lean"
```

```text
has a result: 10, with aMon = 2, aTue = 2, bMon = 4, bTue = 2 and total = 10
```

```text
has a result: 10, with aMon = 2, aTue = 2, bMon = 4 and bTue = 2
```

**No plan.** Last, Monday needs 9 hours:

```sh
cat >> "$work/Hours.lean" <<'LEAN'
#logic_neg_find named.replyAny (Request.any (named.input (needMon := 9))) runNamed
#logic_neg_find direct.reply (Request.value (direct.input (needMon := 9)) (.ofNat 13)) runDirect
LEAN
lake env lean "$work/Hours.lean"
```

```text
no result at this input, since these can't hold together:
  guard 1: aMon ≤ 4
  guard 3: bMon ≤ 4
  guard 5: 9 ≤ aMon + bMon
```

```text
this value is excluded, since these can't hold together:
  guard 1: aMon ≤ 4
  guard 3: bMon ≤ 4
  guard 5: 9 ≤ aMon + bMon
```

`named` says that there is no plan at all. `direct` was asked about 13 hours only, so it answers about 13 only. But look at its list: **the requested value isn't in it**. These three rules conflict by themselves, so no other total can work either.

**How much is too much?** Name the input that you could change, before the request:

```sh
cat >> "$work/Hours.lean" <<'LEAN'
#logic_neg_find (changing := needMon) named.replyAny (Request.any (named.input (needMon := 9))) runNamed
LEAN
lake env lean "$work/Hours.lean"
```

One line is new:

```text
needMon: exactly 1 less is enough (8)
```

**Which of the two should you write?** `direct` is shorter to write and to read. Take `named` when you want to see the total by its name. `(changing := …)` works with both.

## Ben comes on one day only

Monday needs 5 hours again. Ada can do 3 hours a day now, and Ben 4. Ben wants to come on **one of the two days only**: no hours on Monday, **or** none on Tuesday. `<|>` is "or".

Can that work? If Ben stays away on Monday, Ada's 3 hours don't make 5. If Ben stays away on Tuesday, they don't make 4. So there is no plan. The two queries below differ only in the brackets of their last line:

```sh
cat > "$work/OneDay.lean" <<'LEAN'
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Bridge.NegFind

open Cleap.Std
open Cleap.Bridge.NegTable

namespace OneDay

@[logic] def loose : N :=
  let adaDay : N := free; let benDay : N := free
  let aMon : N := free; let aTue : N := free; let bMon : N := free; let bTue : N := free
  atom!(aMon ≤ adaDay) &> atom!(aTue ≤ adaDay) &> atom!(bMon ≤ benDay) &> atom!(bTue ≤ benDay) &>
  atom!(5 ≤ aMon + bMon) &> atom!(4 ≤ aTue + bTue) &>
  atom!(bMon ≤ 0) &> add aMon aTue <|> atom!(bTue ≤ 0) &> add aMon aTue

@[logic] def tight : N :=
  let adaDay : N := free; let benDay : N := free
  let aMon : N := free; let aTue : N := free; let bMon : N := free; let bTue : N := free
  atom!(aMon ≤ adaDay) &> atom!(aTue ≤ adaDay) &> atom!(bMon ≤ benDay) &> atom!(bTue ≤ benDay) &>
  atom!(5 ≤ aMon + bMon) &> atom!(4 ≤ aTue + bTue) &>
  ((atom!(bMon ≤ 0) &> add aMon aTue) <|> (atom!(bTue ≤ 0) &> add aMon aTue))

#logic_graph loose public adaDay benDay
#logic_neg_table loose rules [guardAtom, letFree, guardsClash, alternatives]
def runLoose : RunReport loose.ctx loose.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

#logic_graph tight public adaDay benDay
#logic_neg_table tight rules [guardAtom, letFree, guardsClash, alternatives]
def runTight : RunReport tight.ctx tight.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

#logic_neg_find loose.replyAny (Request.any (loose.input (adaDay := 3) (benDay := 4))) runLoose
#logic_neg_find tight.replyAny (Request.any (tight.input (adaDay := 3) (benDay := 4))) runTight
#logic_neg_find tight.replyAny (Request.any (tight.input (adaDay := 4) (benDay := 4))) runTight
LEAN
lake env lean "$work/OneDay.lean"
```

Lean warns you about `loose` before any question is asked. You didn't have to switch this on:

```text
warning: these guards hold only for the alternative on the left of this `<|>`: `atom!(aMon ≤ adaDay)`, `atom!(aTue ≤ adaDay)`, … (4 more), `atom!(bMon ≤ 0)`
`<|>` binds more loosely than `&>`, so `g &> x <|> y` means `(g &> x) <|> y`.
```

And `loose` has a "plan" in which nobody works at all:

```text
has a result: 0, by alternative 2 of 2, with aMon = 0, aTue = 0, bMon = 0 and bTue = 0
```

**All the rules above went to the left alternative only.** On the right just `bTue ≤ 0` was left, and zeros keep it. The reply is right about the query as written. The query isn't what was meant.

With the brackets the rules count for both alternatives, and the answer is the one that you expect, with a reason for each:

```text
no result at this input, since no alternative has one:
alternative 1 of 2, since these can't hold together:
  guard 1: aMon ≤ 3
  guard 5: 5 ≤ aMon + bMon
  guard 7: bMon ≤ 0
alternative 2 of 2, since these can't hold together:
  guard 2: aTue ≤ 3
  guard 6: 4 ≤ aTue + bTue
  guard 7: bTue ≤ 0
```

If Ada can do 4 hours a day, there is a plan. Ben comes on Monday, and Ada covers Tuesday alone:

```text
has a result: 5, by alternative 2 of 2, with aMon = 1, aTue = 4, bMon = 4 and bTue = 0
```

The alternatives are counted from the left, so alternative 2 is the one in which Ben stays away on Tuesday.

## A reply that proves nothing

In that plan Ada works 5 hours. Can she do with 4 in all? This time ask the older command, `#logic_neg_show`, which looks the answer up in the query's table. Ask it for exactly 5 too, which you have just seen:

```sh
cat >> "$work/OneDay.lean" <<'LEAN'
#logic_neg_show tight.reply (Request.value (tight.input (adaDay := 4) (benDay := 4)) (.ofNat 4)) runTight
#logic_neg_show tight.reply (Request.value (tight.input (adaDay := 4) (benDay := 4)) (.ofNat 5)) runTight
LEAN
lake env lean "$work/OneDay.lean"
```

Lean gives the same reply to both:

```text
unanswered: no rule of the table applies (the checker is exact for the table at this input)
reason: alternative 2 is undecided: the result is not read (a sum of numbers that reads one private unknown, or each of two once)
```

```text
unanswered: no rule of the table applies (the checker is exact for the table at this input)
reason: alternative 2 is undecided: the result is not read (a sum of numbers that reads one private unknown, or each of two once)
```

But the truth isn't the same. You have seen a plan with 5 hours. **An open reply is neither a no nor a yes.** It says only that this question wasn't settled. `#logic_neg_find` asks about the query itself, and settles both:

```sh
cat >> "$work/OneDay.lean" <<'LEAN'
#logic_neg_find tight.reply (Request.value (tight.input (adaDay := 4) (benDay := 4)) (.ofNat 4)) runTight
#logic_neg_find tight.reply (Request.value (tight.input (adaDay := 4) (benDay := 4)) (.ofNat 5)) runTight
LEAN
lake env lean "$work/OneDay.lean"
```

```text
this value is excluded, since no alternative has it:
alternative 1 of 2, since these can't hold together:
  guard 1: aMon ≤ 4
  guard 5: 5 ≤ aMon + bMon
  guard 7: bMon ≤ 0
alternative 2 of 2, since these can't hold together:
  guard 3: bMon ≤ 4
  guard 5: 5 ≤ aMon + bMon
  guard 6: 4 ≤ aTue + bTue
  guard 7: bTue ≤ 0
  the requested value: aMon + aTue ≤ 4
```

```text
has a result: 5, by alternative 2 of 2, with aMon = 1, aTue = 4, bMon = 4 and bTue = 0
```

If Ben is away on Monday, Ada needs 5 hours that day and has 4. If Ben is away on Tuesday, Ada needs all 4 there, and Ben can't do Monday's 5 alone. `#logic_neg_find` can have an open reply too, when its search stops at a limit.

| Reply | What it means | Here |
| --- | --- | --- |
| `has a result` | Proved: this plan keeps every rule. | Monday needs 5, 9 hours in all |
| `this value is excluded` | Proved: no plan has **this** result. | Monday needs 6, 9 hours in all |
| `no result at this input` | Proved: there is **no plan at all**. | Monday needs 9 |
| `unanswered`, `undecided` | **Open.** Nothing is proved either way. | Ada's 4 hours, and her 5, from the table |

## Good to know

- `changing` takes one input at a time. Its answer is about the one number that it names: "8 is enough, and 9 isn't".
- `add` comes from `open Cleap.Std`. In a result write `add a b`; inside `atom!(…)` write `a + b`.
- There is no minus inside a rule: move the term to the other side.

## Your turn

A baker makes loaves, rolls and cakes. A loaf takes 4 places in the oven, a cake 2 and a roll 1, and the oven has `oven` places. The baker wants at least 2 loaves, 6 rolls and 1 cake. The result is the number of things baked.

1. The oven has 24 places. Can the baker make 17 things? And 18? Ask with a direct sum.
2. Now the oven has 15 places. Is there a plan? If not, how many more places does it need?
3. The oven has 19 places, and the baker also wants at least 4 loaves **or** at least 3 cakes. Is there a plan? For this one let the result be the number of loaves.
4. Which of your replies are a no to one number, and which a no to everything?
5. *A harder one, back at the desk.* Lean left open whether Ada can do with 4 hours. Which rule can you add to `tight`, so that Lean settles it when you ask for any result?

Write `$work/Baker.lean` yourself, beginning with the same six lines as `Hours.lean`. When you have an answer, compare it with [the answers](ANSWERS.md).
