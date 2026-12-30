# Answers: the grant

Your names and the order of your rules may differ, and then so do the numbers of the guards. A plan may have other numbers too.

**1. The brackets.**

```sh
cat > "$work/Loose.lean" <<'LEAN'
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Bridge.NegFind

open Cleap.Std
open Cleap.Bridge.NegTable

namespace Loose

@[logic] def desk : N :=
  let hours : N := free; let grant : N := free
  let ada : N := free; let ben : N := free; let agency : N := free
  atom!(hours ≤ 4 * ada + 6 * ben + 8 * agency) &> atom!(95 * ada + 130 * ben + 250 * agency = grant) &>
  (atom!(agency ≤ 0) &> add ada ben) <|> (atom!(ada + ben ≤ 0) &> agency)

#logic_graph desk public hours grant
#logic_neg_table desk rules [guardAtom, letFree, guardsClash, alternatives]
def run : RunReport desk.ctx desk.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

#logic_neg_find desk.replyAny (Request.any (desk.input (hours := 20) (grant := 390))) run
LEAN
lake env lean "$work/Loose.lean"
```

Lean warns before any question:

```text
warning: these guards hold only for the alternative on the left of this `<|>`: `atom!(hours ≤ 4 * ada + 6 * ben + 8 * agency)`, `atom!(95 * ada + 130 * ben + 250 * agency = grant)`
`<|>` binds more loosely than `&>`, so `g &> x <|> y` means `(g &> x) <|> y`.
```

And 390 euros have a "plan", in which nobody comes:

```text
has a result: 0, by alternative 2 of 2, with ada = 0, ben = 0 and agency = 0
```

The hours and the grant are rules for own people only now. For the agency just `ada + ben ≤ 0` is left. The reply is right about the query as written, which isn't the one that was meant.

**2. 475 and 510 work, 480 doesn't.** 475 is five of Ada's shifts, and 510 is four of hers and one of Ben's.

```sh
cat >> "$work/Grant.lean" <<'LEAN'
#logic_neg_find desk.replyAny (Request.any (desk.input (hours := 20) (grant := 475))) run
#logic_neg_find desk.replyAny (Request.any (desk.input (hours := 20) (grant := 480))) run
#logic_neg_find desk.replyAny (Request.any (desk.input (hours := 20) (grant := 510))) run
LEAN
lake env lean "$work/Grant.lean"
```

```text
has a result: 5, by alternative 1 of 2, with ada = 5, ben = 0 and agency = 0
```

```text
no result at this input, since no alternative has one:
alternative 1 of 2, since these can't hold together:
  guard 2: 95·ada + 130·ben + 250·agency ≤ 480
  guard 2: 480 ≤ 95·ada + 130·ben + 250·agency
  guard 3: agency ≤ 0
alternative 2 of 2, since these can't hold together:
  guard 1: 20 ≤ 4·ada + 6·ben + 8·agency
  guard 2: 95·ada + 130·ben + 250·agency ≤ 480
  guard 3: ada + ben ≤ 0
```

```text
has a result: 5, by alternative 1 of 2, with ada = 4, ben = 1 and agency = 0
```

More money isn't always better here, since all of it has to be spent.

**3. Yes, it is.** `all` is the number of shifts or days. Its rule stands before the choice, so it counts for both alternatives.

```sh
cat > "$work/All.lean" <<'LEAN'
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Bridge.NegFind

open Cleap.Std
open Cleap.Bridge.NegTable

namespace All

@[logic] def desk : N :=
  let hours : N := free; let grant : N := free; let all : N := free
  let ada : N := free; let ben : N := free; let agency : N := free
  atom!(hours ≤ 4 * ada + 6 * ben + 8 * agency) &> atom!(95 * ada + 130 * ben + 250 * agency = grant) &>
  atom!(ada + ben + agency = all) &>
  ((atom!(agency ≤ 0) &> add ada ben) <|> (atom!(ada + ben ≤ 0) &> agency))

#logic_graph desk public hours grant all
#logic_neg_table desk rules [guardAtom, letFree, guardsClash, alternatives]
def run : RunReport desk.ctx desk.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

#logic_neg_find desk.replyAny (Request.any (desk.input (hours := 20) (grant := 1000) (all := 4))) run
#logic_neg_find desk.replyAny (Request.any (desk.input (hours := 20) (grant := 1000) (all := 5))) run
LEAN
lake env lean "$work/All.lean"
```

```text
has a result: 4, by alternative 2 of 2, with ada = 0, ben = 0 and agency = 4
```

```text
no result at this input, since no alternative has one:
alternative 1 of 2, since these can't hold together:
  guard 2: 1000 ≤ 95·ada + 130·ben + 250·agency
  guard 3: ada + ben + agency ≤ 5
  guard 4: agency ≤ 0
alternative 2 of 2, since these can't hold together:
  guard 2: 95·ada + 130·ben + 250·agency ≤ 1000
  guard 3: 5 ≤ ada + ben + agency
  guard 4: ada + ben ≤ 0
```

Five shifts cost at most 650 euros, and five agency days cost more than 1000. These are the reasons that you had for `Request.value`. But now the request is for any result, so the reply is "no result at this input", and the number stands in a guard of yours in place of `the requested value`.

**4. Only the agency is settled.** It can't spend exactly 4110 euros. For own people the search stops at its limit, and this time the table stops too. Lean marks such a reply as an error, because nothing was decided.

If a plan for 180 hours exists, it covers 20 hours as well. The larger request leaves fewer plans to look at, and the search finds one:

<!-- refused -->
```sh
cat >> "$work/Grant.lean" <<'LEAN'
#logic_neg_find desk.replyAny (Request.any (desk.input (hours := 20) (grant := 4110))) run
#logic_neg_find desk.replyAny (Request.any (desk.input (hours := 180) (grant := 4110))) run
LEAN
lake env lean "$work/Grant.lean"
```

```text
undecided by the fast search:
alternative 1 of 2 is open, since the first search reached its limits (1000 divisions; 8 rounds), and the second one reached its limits (300 divisions; 40 facts; 8 rounds)
alternative 2 of 2 has no result, since these can't hold together (checked by the kernel):
  guard 2: 95·ada + 130·ben + 250·agency ≤ 4110
  guard 2: 4110 ≤ 95·ada + 130·ben + 250·agency
  guard 3: ada + ben ≤ 0
undecided: the query's table was asked, since not every alternative is decided,
```

```text
has a result: 37, by alternative 1 of 2, with ada = 20, ben = 17 and agency = 0
```

This works in one direction only. If 180 hours had been impossible, you would still know nothing about 20.

**5. The quick search takes up to eight alternatives.** Give each offer brackets of its own, and the whole choice too.

```sh
cat > "$work/Course.lean" <<'LEAN'
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Bridge.NegFind

open Cleap.Std
open Cleap.Bridge.NegTable

namespace Course

@[logic] def eight : N :=
  let least : N := free; let h : N := free
  atom!(least ≤ h) &>
  ((atom!(h = 3) &> h) <|> (atom!(h = 5) &> h) <|> (atom!(h = 8) &> h) <|> (atom!(h = 12) &> h) <|>
   (atom!(h = 15) &> h) <|> (atom!(h = 20) &> h) <|> (atom!(h = 24) &> h) <|> (atom!(h = 30) &> h))

@[logic] def nine : N :=
  let least : N := free; let h : N := free
  atom!(least ≤ h) &>
  ((atom!(h = 3) &> h) <|> (atom!(h = 5) &> h) <|> (atom!(h = 8) &> h) <|> (atom!(h = 12) &> h) <|>
   (atom!(h = 15) &> h) <|> (atom!(h = 20) &> h) <|> (atom!(h = 24) &> h) <|> (atom!(h = 30) &> h) <|> (atom!(h = 40) &> h))

#logic_graph eight public least
#logic_neg_table eight rules [guardAtom, letFree, guardsClash, alternatives]
def run8 : RunReport eight.ctx eight.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

#logic_graph nine public least
#logic_neg_table nine rules [guardAtom, letFree, guardsClash, alternatives]
def run9 : RunReport nine.ctx nine.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

#logic_neg_find eight.replyAny (Request.any (eight.input (least := 25))) run8
#logic_neg_find eight.replyAny (Request.any (eight.input (least := 31))) run8
#logic_neg_find nine.replyAny (Request.any (nine.input (least := 31))) run9
#logic_neg_find nine.replyAny (Request.any (nine.input (least := 41))) run9
LEAN
lake env lean "$work/Course.lean"
```

With eight offers there is one for 25 hours, and none for 31. The second reply has a reason for each of the eight. This is its beginning, and its last reason:

```text
has a result: 30, by alternative 8 of 8, with h = 30
```

```text
no result at this input, since no alternative has one:
alternative 1 of 8, since these can't hold together:
  guard 1: 31 ≤ h
  guard 2: h ≤ 3
```

```text
alternative 8 of 8, since these can't hold together:
  guard 1: 31 ≤ h
  guard 2: h ≤ 30
```

With the ninth offer the reply begins differently:

```text
asked the query's table, as `#logic_neg_show` does, since its choices give 9 alternatives, more than the fast search takes:
has a result: 40, with h = 40
```

The table settles 41 hours too, in other words and at greater length:

```text
asked the query's table, as `#logic_neg_show` does, since its choices give 9 alternatives, more than the fast search takes:
certified: no result at this input, by the rule alternatives
```

**Nine alternatives aren't an error.** Lean only asks in the second way at once. That way can answer, as here, or leave the question open, as in question 4.
