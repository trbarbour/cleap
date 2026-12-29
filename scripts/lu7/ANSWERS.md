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
#logic_neg_find (changing := oven) named.replyAny (Request.any (named.input (oven := 15))) runNamed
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

2. **No, and one more place is enough.** Two loaves, six rolls and a cake take 16 places. `(changing := oven)` asks for the missing number.

```text
no result at this input, since these can't hold together:
  guard 1: 4·loaves + rolls + 2·cakes ≤ 15
  guard 2: 2 ≤ loaves
  guard 3: 6 ≤ rolls
  guard 4: 1 ≤ cakes
oven: exactly 1 more is enough (16)
```

3. **No.** With 4 loaves the baker needs 24 places, with 3 cakes 20.

```text
no result at this input, since no alternative has one:
alternative 1 of 2, since these can't hold together:
  guard 1: 4·loaves + rolls + 2·cakes ≤ 19
  guard 3: 6 ≤ rolls
  guard 4: 1 ≤ cakes
  guard 5: 4 ≤ loaves
alternative 2 of 2, since these can't hold together:
  guard 1: 4·loaves + rolls + 2·cakes ≤ 19
  guard 2: 2 ≤ loaves
  guard 3: 6 ≤ rolls
  guard 5: 3 ≤ cakes
```

One place more is enough, with 3 cakes:

```text
has a result: 2, by alternative 2 of 2, with loaves = 2, rolls = 6 and cakes = 3
```

If you got a plan for 19 places, look for Lean's warning about `<|>`. Without the brackets around the whole choice the oven doesn't count for the cakes, and 3 cakes with nothing else are a "plan".

4. `this value is excluded` says no to 18 things only. The two replies with `no result at this input` say no to everything.

5. **Say it as a rule**: Ada works at most `most` hours in all. The rule stands before the choice, so it counts for both alternatives.

```sh
cat > "$work/Few.lean" <<'LEAN'
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Bridge.NegFind

open Cleap.Std
open Cleap.Bridge.NegTable

namespace Few

@[logic] def few : N :=
  let adaDay : N := free; let benDay : N := free; let most : N := free
  let aMon : N := free; let aTue : N := free; let bMon : N := free; let bTue : N := free
  atom!(aMon ≤ adaDay) &> atom!(aTue ≤ adaDay) &> atom!(bMon ≤ benDay) &> atom!(bTue ≤ benDay) &>
  atom!(5 ≤ aMon + bMon) &> atom!(4 ≤ aTue + bTue) &> atom!(aMon + aTue ≤ most) &>
  ((atom!(bMon ≤ 0) &> add aMon aTue) <|> (atom!(bTue ≤ 0) &> add aMon aTue))

#logic_graph few public adaDay benDay most
#logic_neg_table few rules [guardAtom, letFree, guardsClash, alternatives]
def run : RunReport few.ctx few.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

#logic_neg_find few.replyAny (Request.any (few.input (adaDay := 4) (benDay := 4) (most := 4))) run
#logic_neg_find few.replyAny (Request.any (few.input (adaDay := 4) (benDay := 4) (most := 5))) run
LEAN
lake env lean "$work/Few.lean"
```

At most 4 hours is impossible, and 5 work:

```text
no result at this input, since no alternative has one:
alternative 1 of 2, since these can't hold together:
  guard 1: aMon ≤ 4
  guard 5: 5 ≤ aMon + bMon
  guard 8: bMon ≤ 0
alternative 2 of 2, since these can't hold together:
  guard 3: bMon ≤ 4
  guard 5: 5 ≤ aMon + bMon
  guard 6: 4 ≤ aTue + bTue
  guard 7: aMon + aTue ≤ 4
  guard 8: bTue ≤ 0
```

```text
has a result: 5, by alternative 2 of 2, with aMon = 1, aTue = 4, bMon = 4 and bTue = 0
```
