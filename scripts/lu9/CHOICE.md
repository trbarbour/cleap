# An exercise with a choice: spend a grant to the last euro

Fifteen minutes with one query that has two alternatives. You get a plan, two proofs that there is none, and an alternative that Lean leaves open. The [second desk session](../lu7/TRY.md) is a good start but isn't needed: the file here is whole.

Please note where you stop, what you typed, and what came back. [The readers' log](../lu7/READERS.md) says what helps.

<!-- set-up -->
## Set up

You need git and Lean 4.36.0. [The first session](../../doc/GETTING-STARTED.md) says how to get it, also on NixOS. If you did a desk session before, keep its checkout and its `$work`, and go on with the next section.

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
## The problem

A desk has to be covered for at least `hours` hours. A grant pays for it, and it has to be spent **to the last euro**. There are two ways:

- **Own people.** A shift of Ada's has 4 hours and costs 95 euros. One of Ben's has 6 hours and costs 130.
- **An agency.** A day has 8 hours and costs 250 euros.

It is one or the other, not both. The result is the number of shifts, or of agency days.

```sh
cat > "$work/Grant.lean" <<'LEAN'
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Bridge.NegFind

open Cleap.Std
open Cleap.Bridge.NegTable

namespace Grant

@[logic] def desk : N :=
  let hours : N := free; let grant : N := free
  let ada : N := free; let ben : N := free; let agency : N := free
  atom!(hours ≤ 4 * ada + 6 * ben + 8 * agency) &> atom!(95 * ada + 130 * ben + 250 * agency = grant) &>
  ((atom!(agency ≤ 0) &> add ada ben) <|> (atom!(ada + ben ≤ 0) &> agency))

#logic_graph desk public hours grant
#logic_neg_table desk rules [guardAtom, letFree, guardsClash, alternatives]
def run : RunReport desk.ctx desk.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

#logic_neg_find desk.replyAny (Request.any (desk.input (hours := 20) (grant := 1000))) run
LEAN
lake env lean "$work/Grant.lean"
```

`<|>` is "or". The two rules before it are for both alternatives, because there is a bracket around the whole choice. Look past the messages about generated declarations. The answer is at the end:

```text
has a result: 4, by alternative 2 of 2, with ada = 0, ben = 0 and agency = 4
```

**One alternative with a plan is enough.** The reply says nothing about the other one, own people. (They can't spend exactly 1000 euros.)

## Two times no

Before you ask: is there a plan for 390 euros? And for 500, which is two agency days?

```sh
cat >> "$work/Grant.lean" <<'LEAN'
#logic_neg_find desk.replyAny (Request.any (desk.input (hours := 20) (grant := 390))) run
#logic_neg_find desk.replyAny (Request.any (desk.input (hours := 20) (grant := 500))) run
LEAN
lake env lean "$work/Grant.lean"
```

```text
no result at this input, since no alternative has one:
alternative 1 of 2, since these can't hold together:
  guard 1: 20 ≤ 4·ada + 6·ben + 8·agency
  guard 2: 95·ada + 130·ben + 250·agency ≤ 390
alternative 2 of 2, since these can't hold together:
  guard 1: 20 ≤ 4·ada + 6·ben + 8·agency
  guard 2: 95·ada + 130·ben + 250·agency ≤ 390
```

```text
no result at this input, since no alternative has one:
alternative 1 of 2, since these can't hold together:
  guard 2: 95·ada + 130·ben + 250·agency ≤ 500
  guard 2: 500 ≤ 95·ada + 130·ben + 250·agency
  guard 3: agency ≤ 0
alternative 2 of 2, since these can't hold together:
  guard 1: 20 ≤ 4·ada + 6·ben + 8·agency
  guard 2: 95·ada + 130·ben + 250·agency ≤ 500
  guard 3: ada + ben ≤ 0
```

**"No result" needs a reason for each alternative**, and the reasons can differ:

- 390 euros are too little for 20 hours, whoever comes. Guard 3, which tells the two ways apart, isn't even needed.
- 500 euros would be enough for own people, but no whole number of shifts costs exactly 500. That is why guard 2 stands there twice: `=` is "at most" and "at least". The agency can spend 500, but only for 16 hours.

## Ask the number back

The first reply was "4". Can the result be 4? Can it be 5?

```sh
cat >> "$work/Grant.lean" <<'LEAN'
#logic_neg_find desk.reply (Request.value (desk.input (hours := 20) (grant := 1000)) (.ofNat 4)) run
#logic_neg_find desk.reply (Request.value (desk.input (hours := 20) (grant := 1000)) (.ofNat 5)) run
LEAN
lake env lean "$work/Grant.lean"
```

```text
asked the query's table, as `#logic_neg_show` does, since the query isn't a plain list of guards with a sum as its result:
has a result: 4, with ada = 0, ben = 0 and agency = 4 (checked: every guard holds there, and the result is the requested value)
the result is alternative 2 of 2 (right)
```

```text
asked the query's table, as `#logic_neg_show` does, since the query isn't a plain list of guards with a sum as its result:
unanswered: no rule of the table applies (the checker is exact for the table at this input)
reason: alternative 1 is undecided: the result is not read (a sum of numbers that reads one private unknown, or each of two once)
```

Both replies begin with `asked the query's table`. The quick search doesn't take **one requested number** of a query with a choice, so Lean falls back on the query's table. That takes some seconds.

- For 4 the table has the plan, and Lean checks it. This yes is as good as any other.
- For 5 the table has no answer. **That isn't a no.** Here 5 is in fact impossible, but the reply doesn't say so.
- The table doesn't always confirm a number that you have seen. In [the second desk session](../lu7/TRY.md#a-reply-that-proves-nothing) it leaves one open.

**What to do:** say the number as a rule, before the choice, and ask for any result. Question 3 below tries it.

## One alternative stays open

Now the grant is 3435 euros:

```sh
cat >> "$work/Grant.lean" <<'LEAN'
#logic_neg_find desk.replyAny (Request.any (desk.input (hours := 20) (grant := 3435))) run
LEAN
lake env lean "$work/Grant.lean"
```

```text
undecided by the fast search:
alternative 1 of 2 is open, since the fast search reached one of its own limits (a divisor wasn't tried; the number of rounds)
alternative 2 of 2 has no result, since these can't hold together (checked by the kernel):
  guard 2: 95·ada + 130·ben + 250·agency ≤ 3435
  guard 2: 3435 ≤ 95·ada + 130·ben + 250·agency
  guard 3: ada + ben ≤ 0
asked the query's table, as `#logic_neg_show` does, since not every alternative is decided:
has a result: 31, with ada = 17, ben = 14 and agency = 0
```

Read it in three steps:

1. **Own people: open.** The search stopped at a limit of its own.
2. **The agency: no**, and this part is proved.
3. One open alternative is enough to leave the question open. So Lean asks the table, and this time the table finds a plan, **in the very alternative that was open**.

| Reply | What it means | Here |
| --- | --- | --- |
| `has a result … by alternative 2 of 2` | Proved: this plan keeps every rule. Nothing about the other alternative. | 1000 euros |
| `no result at this input, since no alternative has one` | Proved: there is no plan at all, with a reason for each alternative. | 390 and 500 euros |
| `alternative 1 of 2 is open` | Nothing is proved about this alternative. | own people, 3435 euros |
| `asked the query's table` | The second way of asking. Read what comes after it. | 4: yes. 5: open |

## Your turn

1. Take the query as it is, but leave out the outer brackets around the choice. What does Lean say about it, before any question? What does it answer for 390 euros, and why?
2. Which of these grants work for 20 hours: 475, 480, 510? Decide on paper first.
3. Can the desk be covered with exactly 5 shifts or days for 1000 euros? Make Lean settle it.
4. Ask for 20 hours and 4110 euros. What is proved, and what is open? Then find a plan with one more question. *Hint: a plan for many hours is also a plan for 20.*
5. A course is offered in lengths of 3, 5, 8, 12, 15, 20, 24 and 30 hours. Write a query with one alternative for each, and an input `least`. Ask for 25 hours, and for 31. Then add a ninth offer of 40 hours and ask for 31 again. What changes at the beginning of the reply?

When you have an answer, compare it with [the answers](ANSWERS.md).
