# Your own first query

Twenty minutes. You start from a file that works, write a small query of your own, change it, and see what Lean says at each step, also when it says that it can't help. [Two alternatives at once](../lu11/TOGETHER.md) uses the same boxes, but you don't need it first.

**Please write down your guesses before you run anything**, and what you typed when something went wrong. [A short form](FEEDBACK.md) has room for both.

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
## A file that works

```sh
cp scripts/lu12/Start.lean "$work/Start.lean"
lake env lean "$work/Start.lean"
```

Open the file in your editor. It has five numbered parts: the query, the names that you give with each request, the table, the limits and the questions. The query is about full boxes: of 6, at most three, or of 10, at most two, and these count double. Look past the messages about generated declarations, and you find the two replies:

```text
has a result: 4, by alternative 2 of 2, with x = 2
```

```text
this value is excluded, since no alternative has it:
```

20 things fill two boxes of 10, which count as 4. 3 isn't a result for 20 things.

**A query of your own needs the same five parts.** Only the query has to be thought about. In the others you change the names.

## Two equal teams

A games evening: two teams **of the same size**, with at least one player each. A team sits on one bench, and `seats` is how many fit. The result is the number of players.

Guess first, for benches with 4 seats:

1. Are 8 players possible?
2. Are 7?

```sh
cat > "$work/Own.lean" <<'LEAN'
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Bridge.NegFind

open Cleap.Std
open Cleap.Bridge.NegTable

namespace Own

@[logic] def teams : N :=
  let seats : N := free
  let team : N := (let n : N := free; atom!(1 ≤ n) &> atom!(n ≤ seats) &> n)
  add team team

#logic_graph teams public seats
#logic_neg_table teams rules [guardAtom, letFree, valueGuard, guardsClash, alternatives]
def runTeams : RunReport teams.ctx teams.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

#logic_neg_find teams.reply (Request.value (teams.input 4) (.ofNat 8)) runTeams
#logic_neg_find teams.reply (Request.value (teams.input 4) (.ofNat 7)) runTeams
LEAN
lake env lean "$work/Own.lean"
```

- `free` is a number that Lean may choose, or that you give, if it is listed after `public`.
- `atom!(…)` is a rule, and `&>` puts it in front of what follows.
- `add team team` is the sum. Results are of type `N`, so it isn't written with `+`.

```text
has a result: 8, with n = 4
```

```text
this value is excluded, since these can't hold together:
  the requested value: 2·n ≤ 7
  the requested value: 7 ≤ 2·n
```

**A name stands for one number, however often you use it.** `team` is chosen once, so both teams have that size, and the reply speaks of `2·n`. For two teams that may differ you need two names.

## A second way to play

One team can also play against the host: then there is one player more than the team has. `<|>` is "or", and `.succ team` is one more than `team`.

```sh
cat >> "$work/Own.lean" <<'LEAN'

@[logic] def evening : N :=
  let seats : N := free
  let team : N := (let n : N := free; atom!(1 ≤ n) &> atom!(n ≤ seats) &> n)
  add team team <|> .succ team

#logic_graph evening public seats
#logic_neg_table evening rules [guardAtom, letFree, valueGuard, guardsClash, alternatives]
def runEvening : RunReport evening.ctx evening.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

#logic_neg_find evening.reply (Request.value (evening.input 4) (.ofNat 8)) runEvening
LEAN
lake env lean "$work/Own.lean"
```

```text
has a result: 8, by alternative 1 of 2, with n = 4
```

Both ways use the same `team`, so its rules are written once. Lean names its number by the inner name, `n`.

## Seven players

Guess: how many seats does a bench need for 7 players, and which way do they play?

```sh
cat >> "$work/Own.lean" <<'LEAN'
#logic_neg_find (changing := seats) evening.reply (Request.value (evening.input 4) (.ofNat 7)) runEvening
LEAN
lake env lean "$work/Own.lean"
```

```text
this value is excluded, since no alternative has it:
alternative 1 of 2, since these can't hold together:
  the requested value: 2·n ≤ 7
  the requested value: 7 ≤ 2·n
alternative 2 of 2, since these can't hold together:
  guard 2: n ≤ 4
  the requested value: 7 ≤ n + 1
seats, for the result 7: exactly 2 more is enough (6), by alternative 2 of 2
```

Two equal teams never make 7, whatever the bench. One team of 6 and the host do.

**Check it by asking again**, with 6 seats and also with 5, since "exactly" says that 5 aren't enough:

```sh
cat >> "$work/Own.lean" <<'LEAN'
#logic_neg_find evening.reply (Request.value (evening.input 6) (.ofNat 7)) runEvening
#logic_neg_find evening.reply (Request.value (evening.input 5) (.ofNat 7)) runEvening
LEAN
lake env lean "$work/Own.lean"
```

```text
has a result: 7, by alternative 2 of 2, with n = 6
```

```text
alternative 2 of 2, since these can't hold together:
  guard 2: n ≤ 5
  the requested value: 7 ≤ n + 1
```

## When Lean can't help

Other ways to play: one team and the host, or one team where everybody brings a friend. So a team of 3 gives 4 players or 6. The second way is now a function of its own, `friends`, which calls itself: it takes one player away, counts two, and goes on with the rest.

Guess: 6 players, with 3 seats. What should Lean say?

```sh
cat >> "$work/Own.lean" <<'LEAN'

@[logic] def friends : N → N
  | .zero => .zero
  | .succ rest => .succ (.succ (friends rest))

@[logic] def guests : N :=
  let seats : N := free
  let team : N := (let n : N := free; atom!(1 ≤ n) &> atom!(n ≤ seats) &> n)
  .succ team <|> friends team

#logic_graph guests public seats
#logic_neg_table guests rules [guardAtom, letFree, valueGuard, guardsClash, alternatives]
def runGuests : RunReport guests.ctx guests.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

#logic_neg_find guests.reply (Request.value (guests.input 3) (.ofNat 6)) runGuests
LEAN
lake env lean "$work/Own.lean"
```

```text
undecided by the fast search:
alternative 1 of 2 hasn't this value, since these can't hold together (checked by the kernel):
  guard 2: n ≤ 3
  the requested value: 6 ≤ n + 1
alternative 2 of 2 is open, since it isn't a plain list of guards with a sum as its result
asked the query's table, as `#logic_neg_show` does, since not every alternative is decided:
unanswered: no rule of the table applies
```

**This isn't a no.** You know that 6 is possible. Lean says that it can't read the second way, and that the table has no evidence either.

**What helps: write the function as a rule with one more unknown.** `all` are the people who play, and they are twice as many as the team:

```sh
cat >> "$work/Own.lean" <<'LEAN'

@[logic] def paired : N :=
  let seats : N := free
  let team : N := (let n : N := free; atom!(1 ≤ n) &> atom!(n ≤ seats) &> n)
  let all : N := free
  .succ team <|> (atom!(all = 2 * team) &> all)

#logic_graph paired public seats
#logic_neg_table paired rules [guardAtom, letFree, valueGuard, guardsClash, alternatives]
def runPaired : RunReport paired.ctx paired.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

#logic_neg_find paired.reply (Request.value (paired.input 3) (.ofNat 6)) runPaired
#logic_neg_find (changing := seats) paired.reply (Request.value (paired.input 1) (.ofNat 6)) runPaired
LEAN
lake env lean "$work/Own.lean"
```

```text
has a result: 6, by alternative 2 of 2, with n = 3 and all = 6
```

```text
seats, for the result 6: exactly 2 more is enough (3), by alternative 2 of 2
```

`paired` is another query. That it means the same as `guests` is your own claim, not Lean's.

**The table alone knows less than the search.** Ask it about the evening, where the search has already excluded 7:

```sh
cat >> "$work/Own.lean" <<'LEAN'
#logic_neg_show evening.reply (Request.value (evening.input 4) (.ofNat 7)) runEvening
LEAN
lake env lean "$work/Own.lean"
```

```text
unanswered: no rule of the table applies
```

| Lean says | It means | Try |
| --- | --- | --- |
| `unanswered: no rule of the table applies` | the table has no evidence. That is neither yes nor no | ask with `#logic_neg_find`, which searches first |
| `isn't a plain list of guards with a sum as its result` | the search can't read the query, or this way of it | write a function that calls itself as a rule with one more unknown, as in `paired`. Simple cases need no rewriting: Lean reads a `match` on a number, with up to eight cases in all |
| `how it has to change isn't read for this query` | the reply above that line holds, but there is no repair | the same |
| `reached its limits` | the search stopped before it knew | smaller numbers, or one question for each number |
| `failed to synthesize instance of type class OfNat N 3` | a numeral stands outside a rule | write `.succ` for one more, or use an unknown with a rule such as `atom!(guests = 3)` |

If nothing helps, choose another number for the input yourself and ask again. A reply `has a result` or `is excluded` is checked by the kernel, whoever chose the number.

## Your turn

1. Which numbers of players does `evening` have for benches with 2 seats? Write down all, then ask for two of them and for one that you left out.
2. Ask how `seats` has to change for 10 players, starting from 4. Check the proposal.
3. Now let the two teams differ in size, in a new query `mixed`, without the host. *Hint: two unknowns.* Are 7 players possible with 4 seats?
4. Write a query about something of your own, with one input, one unknown and at most two ways. Say beforehand which result should be possible and which shouldn't. Ask for both.

For the first three there are [answers](ANSWERS.md). The fourth has none: there your own two guesses are the check. When Lean disagrees with you, please note both on [the form](FEEDBACK.md).
