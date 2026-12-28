# Answers: the club's tickets

Your names and the order of your rules may differ, and then so do the numbers of the guards. A plan may have other numbers too.

```sh
cat > "$work/Tickets.lean" <<'LEAN'
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Bridge.NegFind

open Cleap.Std (N)
open Cleap.Bridge.NegTable

namespace Tickets

@[logic] def show_ : N :=
  let seats : N := free; let coins : N := free
  let adults : N := free; let children : N := free; let tickets : N := free
  atom!(adults + children ≤ seats) &> atom!(coins ≤ 5 * adults + 3 * children) &> atom!(4 ≤ children) &>
  atom!(adults + children = tickets) &> tickets

#logic_graph show_ public seats coins
#logic_neg_table show_ rules [guardAtom, letFree]
def run : RunReport show_.ctx show_.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

#logic_neg_find show_.replyAny (Request.any (show_.input (seats := 10) (coins := 40))) run
#logic_neg_find show_.replyAny (Request.any (show_.input (seats := 10) (coins := 43))) run
#logic_neg_find show_.reply (Request.value (show_.input (seats := 10) (coins := 35)) (.ofNat 8)) run
#logic_neg_find show_.reply (Request.value (show_.input (seats := 10) (coins := 35)) (.ofNat 9)) run
LEAN
lake env lean "$work/Tickets.lean"
```

1. **Yes**, for instance with 5 of each:

```text
has a result: 10, with adults = 5, children = 5 and tickets = 10
```

2. **No.** The seats, the coins and the four children conflict. Six adults and four children pay 42 at most.

```text
no result at this input, since these can't hold together:
  guard 1: adults + children ≤ 10
  guard 2: 43 ≤ 5·adults + 3·children
  guard 3: 4 ≤ children
```

3. **Not with 8 tickets, but with 9.** Four adults and four children pay 32. One child more makes 35.

```text
this value is excluded, since these can't hold together:
  guard 2: 35 ≤ 5·adults + 3·children
  guard 3: 4 ≤ children
  guard 4: adults + children ≤ tickets
  the requested value: tickets ≤ 8
```

```text
has a result: 9, with adults = 4, children = 5 and tickets = 9
```

4. `this value is excluded` says no to 8 tickets only: 9 work with the same seats and coins. `no result at this input` says no to every number of tickets.
