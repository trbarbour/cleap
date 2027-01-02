# Enough, or the nearest?

Ten minutes. Lean proposes a change that works. Is it the smallest one? You predict, check the proposal, and then check a smaller change yourself. This goes on from [your own first query](../lu12/OWN.md), but the file here is whole.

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

A games evening. A bench has `seats` places, and each team sits on one bench. All teams have the same size. The result is the number of people who play. There are two ways:

- **two teams**, and everybody plays, or
- **three teams**, and one person is the referee and doesn't play.

Lean can read the first way. The second is written so that it can't: `triple` below is a function that calls itself.

There are 4 seats to a bench. You want 14 players, and later 16.

1. For 14 Lean says: "3 more is enough (7)". Do benches with 7 seats really do?
2. Does that line also say that 7 is the **nearest** number?
3. **Is** 7 the nearest? Use a pencil, not Lean.
4. For 16 Lean says: "4 more is enough (8)". The same two questions.

## What Lean proposes

```sh
cat > "$work/Nearest.lean" <<'LEAN'
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Bridge.NegFind

open Cleap.Std
open Cleap.Bridge.NegTable

namespace Nearest

@[logic] def triple : N → N
  | .zero => .zero
  | .succ rest => .succ (.succ (.succ (triple rest)))

@[logic] def games : N :=
  let seats : N := free
  let team : N := free
  atom!(1 ≤ team) &> atom!(team ≤ seats) &>
    (add team team <|>
      (match triple team with | .zero => .zero | .succ rest => rest))

#logic_graph games public seats
#logic_neg_table games rules [guardAtom, letFree, valueGuard, guardsClash, alternatives]
def runGames : RunReport games.ctx games.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

#logic_neg_find (changing := seats) games.reply (Request.value (games.input 4) (.ofNat 14)) runGames
#logic_neg_find (changing := seats) games.reply (Request.value (games.input 4) (.ofNat 16)) runGames
LEAN
lake env lean "$work/Nearest.lean"
```

Look for the two lines that begin with `seats`:

```text
seats, for the result 14: the fast search hasn't decided about 4 itself; 3 more is enough (7), by alternative 1 of 2; whether a smaller change is enough is undecided, since alternative 2 of 2 is open from 5 up to 6 (it isn't a plain list of guards with a sum as its result); whether less helps is undecided, since alternative 2 of 2 is open from 3 down to 0
```

```text
seats, for the result 16: the fast search hasn't decided about 4 itself; 4 more is enough (8), by alternative 1 of 2; whether a smaller change is enough is undecided, since alternative 2 of 2 is open from 5 up to 7 (it isn't a plain list of guards with a sum as its result); whether less helps is undecided, since alternative 2 of 2 is open from 3 down to 0
```

There is no "exactly" here. Each line has three parts about more seats:

| For 14 players | It means |
| --- | --- |
| `3 more is enough (7), by alternative 1 of 2` | 7 seats do, with two teams. This is proved |
| `whether a smaller change is enough is undecided` | 7 may be the nearest number or not |
| `alternative 2 of 2 is open from 5 up to 6` | these are the numbers to look at, and the way to look at |

For two teams alone, 7 is the nearest: Lean has excluded 5 and 6 there. Only the three teams are open.

## Check the proposal

Enter 7 yourself:

```sh
cat >> "$work/Nearest.lean" <<'LEAN'
#logic_neg_find games.reply (Request.value (games.input 7) (.ofNat 14)) runGames
LEAN
lake env lean "$work/Nearest.lean"
```

```text
has a result: 14, by alternative 1 of 2, with team = 7
```

So it is **enough**. Whether it is the nearest, this can't tell you: you asked about 7 only.

## Check a smaller change

Ask about 5 in the same way:

```sh
cat >> "$work/Nearest.lean" <<'LEAN'
#logic_neg_find games.reply (Request.value (games.input 5) (.ofNat 14)) runGames
LEAN
lake env lean "$work/Nearest.lean"
```

```text
undecided by the fast search:
alternative 1 of 2 hasn't this value, since these can't hold together (checked by the kernel):
  guard 2: team ≤ 5
  the requested value: 14 ≤ 2·team
alternative 2 of 2 is open, since it isn't a plain list of guards with a sum as its result
```

Asking again doesn't help, because the second way is as unreadable as before. Take the pencil: three teams of 5 are 15 people, one is the referee, and **14 play. 5 seats do.**

Lean can confirm it, if the second way is written as a rule. `rest` are the people who play, and with the referee they fill three teams:

```sh
cat >> "$work/Nearest.lean" <<'LEAN'

@[logic] def ruled : N :=
  let seats : N := free
  let team : N := free
  let rest : N := free
  atom!(1 ≤ team) &> atom!(team ≤ seats) &>
    (add team team <|> (atom!(rest + 1 = 3 * team) &> rest))

#logic_graph ruled public seats
#logic_neg_table ruled rules [guardAtom, letFree, valueGuard, guardsClash, alternatives]
def runRuled : RunReport ruled.ctx ruled.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

#logic_neg_find ruled.reply (Request.value (ruled.input 5) (.ofNat 14)) runRuled
#logic_neg_find (changing := seats) ruled.reply (Request.value (ruled.input 4) (.ofNat 14)) runRuled
LEAN
lake env lean "$work/Nearest.lean"
```

```text
has a result: 14, by alternative 2 of 2, with team = 5 and rest = 14
```

```text
seats, for the result 14: exactly 1 more is enough (5), by alternative 2 of 2
```

**Now it says "exactly".** 7 was enough, and 5 is the nearest. The first line wasn't wrong: it said that 5 and 6 were open.

`ruled` is another query. That it means the same as `games` is your own claim, so your pencil is still needed.

## Your turn

1. Settle 16 players in the same two ways, first with the pencil for 5, 6 and 7 seats, then with `ruled`. Is the proposal of 8 the nearest here?
2. Both lines for `games` looked alike. What made the difference between 14 and 16?
3. Find a number of players for which one seat more than 4 is the nearest change, and which only two teams can do. Check it with `ruled`.

Compare with [the answers](ANSWERS.md).
