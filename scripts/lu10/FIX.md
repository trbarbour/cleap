# Fix the request, or change the input

Twenty minutes with replies that say no. Sometimes you asked for the wrong number, and sometimes the input has to change. Lean can help with both, and it says how sure it is. [The exercise with a choice](../lu9/CHOICE.md) has the same desk and is a good start, but isn't needed: the file here is whole.

**Please predict before you run anything.** Your wrong guesses are the most useful part. [The readers' log](../lu7/READERS.md) says what to note.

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

**Ada alone.** A shift has 4 hours. Ada has to cover `hours` hours in at most `most` shifts. The result is the number of shifts.

**The desk.** At least `hours` hours, and a grant that has to be spent **to the last euro**. Either own people come: Ada for 4 hours and 95 euros a shift, Ben for 6 hours and 130 euros. Or an agency comes, for 8 hours and 250 euros a day. The result is the number of shifts or days.

Write down a guess for each. "I don't know" is fine.

1. Ada alone, 20 hours, at most 6 shifts: are 5 shifts possible?
2. The same: are 9 possible? If not, which other numbers aren't?
3. The desk, 20 hours, 500 euros: there is no plan. Which grant is the nearest one that works?
4. The desk, 130 hours, 2870 euros: there is no plan. Suppose Lean says that 124 hours are enough. Do you know then that 125 are too many?
5. The desk, 160 hours, 3435 euros: there is no plan. Suppose Lean says that at least 7 hours less are *needed*. Is there a plan for 153?

## Fix the request

```sh
cat > "$work/Fix.lean" <<'LEAN'
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Bridge.NegFind

open Cleap.Std
open Cleap.Bridge.NegTable

namespace Fix

@[logic] def alone : N :=
  let hours : N := free; let most : N := free
  let ada : N := free
  atom!(hours ≤ 4 * ada) &> atom!(ada ≤ most) &> ada

#logic_graph alone public hours most
#logic_neg_table alone rules [guardAtom, letFree, valueGuard]
def runAlone : RunReport alone.ctx alone.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

#logic_neg_show alone.reply (Request.value (alone.input (hours := 20) (most := 6)) (.ofNat 5)) runAlone
#logic_neg_show (explaining) alone.reply (Request.value (alone.input (hours := 20) (most := 6)) (.ofNat 9)) runAlone
LEAN
lake env lean "$work/Fix.lean"
```

`#logic_neg_show` asks the query's table. Look past the messages about generated declarations. The answers are at the end:

```text
has a result: 5, with ada = 5
```

```text
certified: this value is excluded, by the rule valueGuard
```

With `(explaining)` there is more below the second answer:

```text
how much is excluded: no result is 9 or more
by guard 2 alone:
  guard 2: ada ≤ 6
in 2 cases:
  if ada ≤ 8: none is 9 or more
  if ada ≥ 9: no result, by guard 2
```

So a larger number won't help. **Fix the request**: ask for fewer shifts. The guard says how many are allowed. But look again: the first line says "9 or more", and 7 and 8 aren't possible either. **This evidence is about your request. It needn't be the whole truth.** Ask for 7, and it says more:

```sh
cat >> "$work/Fix.lean" <<'LEAN'
#logic_neg_show (explaining) alone.reply (Request.value (alone.input (hours := 20) (most := 6)) (.ofNat 7)) runAlone
#logic_neg_show alone.reply (Request.value (alone.input (hours := 20) (most := 6)) (.ofNat 6)) runAlone
LEAN
lake env lean "$work/Fix.lean"
```

```text
how much is excluded: no result is 7 or more
```

```text
has a result: 6, with ada = 6
```

## Change the input: an exact number

Now the desk. No request can be right here, because there is no plan at all. So an input has to change, and `(changing := grant)` asks how:

```sh
cat >> "$work/Fix.lean" <<'LEAN'
@[logic] def desk : N :=
  let hours : N := free; let grant : N := free
  let ada : N := free; let ben : N := free; let agency : N := free
  atom!(hours ≤ 4 * ada + 6 * ben + 8 * agency) &> atom!(95 * ada + 130 * ben + 250 * agency = grant) &>
  ((atom!(agency ≤ 0) &> add ada ben) <|> (atom!(ada + ben ≤ 0) &> agency))

#logic_graph desk public hours grant
#logic_neg_table desk rules [guardAtom, letFree, guardsClash, alternatives]
def run : RunReport desk.ctx desk.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

#logic_neg_find (changing := grant) desk.replyAny (Request.any (desk.input (hours := 20) (grant := 500))) run
LEAN
lake env lean "$work/Fix.lean"
```

The message begins with `no result at this input` and a reason for each alternative. Then comes this line:

```text
grant: exactly 10 more is enough (510), by alternative 1 of 2; exactly 15 less is enough (485), by alternative 1 of 2
```

**"Exactly" says two things:** 510 works, and nothing between 500 and 510 does. The same on the other side. It says nothing about 515, which fails again, because the grant has to be spent exactly.

## Enough, needed, open

Some replies prove less. Ask how the hours have to change, for questions 4 and 5:

```sh
cat >> "$work/Fix.lean" <<'LEAN'
#logic_neg_find (changing := hours) desk.replyAny (Request.any (desk.input (hours := 130) (grant := 2870))) run
#logic_neg_find (changing := hours) desk.replyAny (Request.any (desk.input (hours := 160) (grant := 3435))) run
LEAN
lake env lean "$work/Fix.lean"
```

```text
hours: 6 less is enough (124), by alternative 1 of 2; at least 3 less is needed (127), and whether a smaller change is enough is undecided, since alternative 1 of 2 is open (the fast search reached one of its own limits)
```

```text
hours: at least 7 less is needed (153), and whether that is enough is undecided, since alternative 1 of 2 is open (the fast search reached one of its own limits)
```

| The line says | Proved | Open |
| --- | --- | --- |
| `exactly 10 more is enough (510)` | 510 works, 501 to 509 don't | 511 and beyond |
| `6 less is enough (124)`, `at least 3 less is needed (127)` | 124 works, 128 and 129 don't | **125, 126 and 127** |
| `at least 7 less is needed (153)` | 154 to 159 don't work | **153, and everything below** |

There is no "exactly" in the last two rows. An open number is neither a yes nor a no. You can ask for it by itself, and exercises 1 and 2 do that.

## One number and a change, together

For 1000 euros the desk has a plan with 4 agency days. You want exactly **5** shifts or days. Which grant would do?

```sh
cat >> "$work/Fix.lean" <<'LEAN'
#logic_neg_find (changing := grant) desk.reply (Request.value (desk.input (hours := 20) (grant := 1000)) (.ofNat 5)) run
LEAN
lake env lean "$work/Fix.lean"
```

```text
this value is excluded, since no alternative has it:
```

```text
grant: how it has to change is only said for a request for any result (`Request.any`)
```

The command can't combine the two. **The way around:** make the number an input. `all` is the number of shifts or days, and its rule stands before the choice. Then ask for any result.

```sh
cat >> "$work/Fix.lean" <<'LEAN'
@[logic] def fixed : N :=
  let hours : N := free; let grant : N := free; let all : N := free
  let ada : N := free; let ben : N := free; let agency : N := free
  atom!(hours ≤ 4 * ada + 6 * ben + 8 * agency) &> atom!(95 * ada + 130 * ben + 250 * agency = grant) &>
  atom!(ada + ben + agency = all) &>
  ((atom!(agency ≤ 0) &> add ada ben) <|> (atom!(ada + ben ≤ 0) &> agency))

#logic_graph fixed public hours grant all
#logic_neg_table fixed rules [guardAtom, letFree, guardsClash, alternatives]
def runFixed : RunReport fixed.ctx fixed.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

#logic_neg_find (changing := grant) fixed.replyAny (Request.any (fixed.input (hours := 20) (grant := 1000) (all := 5))) runFixed
LEAN
lake env lean "$work/Fix.lean"
```

```text
grant: exactly 250 more is enough (1250), by alternative 2 of 2; exactly 350 less is enough (650), by alternative 1 of 2
```

`fixed` is another query, and only you know that it means the same. **So check the result on the desk itself:**

```sh
cat >> "$work/Fix.lean" <<'LEAN'
#logic_neg_find desk.reply (Request.value (desk.input (hours := 20) (grant := 1250)) (.ofNat 5)) run
#logic_neg_find desk.reply (Request.value (desk.input (hours := 20) (grant := 650)) (.ofNat 5)) run
LEAN
lake env lean "$work/Fix.lean"
```

```text
has a result: 5, by alternative 2 of 2, with ada = 0, ben = 0 and agency = 5
```

```text
has a result: 5, by alternative 1 of 2, with ada = 0, ben = 5 and agency = 0
```

This proves that the two grants work for the desk. That nothing nearer does is proved for `fixed` only.

## Your turn

1. Settle question 4: which is the largest number of hours that 2870 euros can cover?
2. Settle question 5 in the same way, for 3435 euros.
3. The desk, 40 hours, 1000 euros. Which is the smaller change, the hours or the grant? Predict it, then ask for both.
4. Ada alone, 20 hours, at most 6 shifts: ask with `(explaining)` whether 4 shifts are possible. Do you have to fix the request upwards or downwards? Then give Ada at most 4 shifts and make Lean say how `most` has to change.
5. Look at your five predictions again. Which were wrong, and which word in the reply would have told you?

When you have an answer, compare it with [the answers](ANSWERS.md).
