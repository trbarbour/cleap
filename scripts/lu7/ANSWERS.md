# Answers: the baker

Your names and the order of your rules may differ, and then so do the numbers of the guards. A plan may have other numbers too.

```sh
cat > "$work/Baker.lean" <<'LEAN'
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Bridge.NegFind

open Cleap.Std
open Cleap.Bridge.NegTable

namespace Baker

@[logic] def direct : N :=
  let oven : N := free
  let loaves : N := free; let rolls : N := free; let cakes : N := free
  atom!(4 * loaves + rolls + 2 * cakes ≤ oven) &> atom!(2 ≤ loaves) &> atom!(6 ≤ rolls) &> atom!(1 ≤ cakes) &>
  add loaves (add rolls cakes)

@[logic] def named : N :=
  let oven : N := free
  let loaves : N := free; let rolls : N := free; let cakes : N := free; let things : N := free
  atom!(4 * loaves + rolls + 2 * cakes ≤ oven) &> atom!(2 ≤ loaves) &> atom!(6 ≤ rolls) &> atom!(1 ≤ cakes) &>
  atom!(loaves + rolls + cakes = things) &> things

@[logic] def wish : N :=
  let oven : N := free
  let loaves : N := free; let rolls : N := free; let cakes : N := free
  atom!(4 * loaves + rolls + 2 * cakes ≤ oven) &> atom!(2 ≤ loaves) &> atom!(6 ≤ rolls) &> atom!(1 ≤ cakes) &>
  ((atom!(4 ≤ loaves) &> loaves) <|> (atom!(3 ≤ cakes) &> loaves))

#logic_graph direct public oven
#logic_neg_table direct rules [guardAtom, letFree]
def runDirect : RunReport direct.ctx direct.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

#logic_graph named public oven
#logic_neg_table named rules [guardAtom, letFree]
def runNamed : RunReport named.ctx named.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

#logic_graph wish public oven
#logic_neg_table wish rules [guardAtom, letFree, guardsClash, alternatives]
def runWish : RunReport wish.ctx wish.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

#logic_neg_find direct.reply (Request.value (direct.input (oven := 24)) (.ofNat 17)) runDirect
#logic_neg_find direct.reply (Request.value (direct.input (oven := 24)) (.ofNat 18)) runDirect
#logic_neg_find direct.replyAny (Request.any (direct.input (oven := 24))) runDirect
#logic_neg_find named.replyAny (Request.any (named.input (oven := 24))) runNamed
#logic_neg_find named.replyAny (Request.any (named.input (oven := 15))) runNamed
#logic_neg_find wish.replyAny (Request.any (wish.input (oven := 19))) runWish
#logic_neg_find wish.replyAny (Request.any (wish.input (oven := 20))) runWish
LEAN
lake env lean "$work/Baker.lean"
```

1. **17 things, but not 18.** Two loaves and a cake take 10 places, which leaves 14 for rolls.

```text
has a result: 17, with loaves = 2, rolls = 14 and cakes = 1
```

```text
this value is excluded, since these can't hold together:
  guard 1: 4·loaves + rolls + 2·cakes ≤ 24
  guard 2: 2 ≤ loaves
  guard 4: 1 ≤ cakes
  the requested value: 18 ≤ loaves + rolls + cakes
```

2. **Yes, of course: the plan with 17 is one.** But the direct query leaves "any result" open, since its result is a sum of three numbers:

```text
reason: undecided: no witness is looked for, since the result is not read as a sum of numbers
```

Give the total a name, `atom!(loaves + rolls + cakes = things) &> things`, and ask again:

```text
has a result: 9, with loaves = 2, rolls = 6, cakes = 1 and things = 9
```

3. **No.** Two loaves, six rolls and a cake take 16 places.

```text
no result at this input, since these can't hold together:
  guard 1: 4·loaves + rolls + 2·cakes ≤ 15
  guard 2: 2 ≤ loaves
  guard 3: 6 ≤ rolls
  guard 4: 1 ≤ cakes
```

4. **No.** With 4 loaves the baker needs 24 places, with 3 cakes 20.

```text
certified: no result at this input, by the rule alternatives
```

One place more is enough, with 3 cakes:

```text
has a result: 2, with loaves = 2, rolls = 6 and cakes = 3
```

If you got a plan for 19 places, look for Lean's warning about `<|>`. Without the brackets around the whole choice the oven doesn't count for the cakes, and 3 cakes with nothing else are a "plan".

5. `this value is excluded` says no to 18 things only. The two replies with `no result at this input` say no to everything. The open reply in 2 says no to nothing.
