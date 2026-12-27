{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29N, closed cases with results written by hand. The keys: `b` is the one of `five-six`,
-- and `a` and `c` are only in the first tree.
module CA29N.Controls where

open import Kics.Base
open import Kics.Runtime
open import CA13A.Stream using (Stream ; yield ; done)
open import CA20L.Priced using (priced)
open import CA23R.Routes using (going-on)
open import CA25P.Controls using (one-two ; five-six)
open import CA28M.Client using (Record ; Event ; gives ; spent ; the-keys ; a-record ; nothing-more ; results)
open import CA28M.Controls using (a ; b ; c ; out-and-in)
open import CA29N.Kept

asking : Nat → Nat → Decisions → Tree Nat → Tree Nat → Stream (Event (Nat × Nat))
asking budget n δ t u = Keeping.asked-once (going-on ret) budget n δ t u

------------------------------------------------------------------------
-- 1. The answers of a way

way : Decisions
way = (a , true) ∷ (b , false) ∷ (c , true) ∷ []

answers-of-way : ask-all (b ∷ []) way ≡ (false , true , false , tt)
answers-of-way = refl

-- Only `b` is noted, and the fuel is what was left at `b`: one more than now.
read-off : (noted-by way (false , true , false , tt) ≡ (b , false) ∷ []) × (begun-by way (false , true , false , tt) 5 ≡ 6)
read-off = refl , refl

-- No decision is on a key of the second tree: all of the fuel, and nothing is noted.
none : (noted-by way (false , false , false , tt) ≡ []) × (begun-by way (false , false , false , tt) 5 ≡ 8)
none = refl , refl

------------------------------------------------------------------------
-- 2. One decision down, over to the other side, and back. The outer record is `outer`.

outer inner : Record Nat
outer = priced [] 7
inner = priced [] 9

above : State Nat []
above = ready five-six (b ∷ []) 20 tt (just outer)

-- A key that is irrelevant to the second tree. The record stays in scope, below and above.
irrelevant : (enter c false above ≡ ready five-six (b ∷ []) 20 (false , tt) (just outer))
           × ((turn c true (enter c false above) ≡ ready five-six (b ∷ []) 20 (false , tt) (just outer)) × (leave {i = c} {b = true} above (turn c true (enter c false above)) ≡ above))
irrelevant = refl , refl , refl

-- A key of the second tree. Below it there is no record, on neither side. Above it, the outer one is there again.
restored : (enter b false above ≡ ready five-six (b ∷ []) 20 (true , tt) nothing)
         × ((turn b {false} true (ready five-six (b ∷ []) 11 (true , tt) (just inner)) ≡ ready five-six (b ∷ []) 11 (true , tt) nothing)
         × (leave {i = b} {b = true} above (ready five-six (b ∷ []) 2 (true , tt) (just inner)) ≡ ready five-six (b ∷ []) 2 tt (just outer)))
restored = refl , refl , refl

------------------------------------------------------------------------
-- 3. Whole runs. `out-and-in` decides `a`, then `c`, which the second tree doesn't have, and then `b` on one side only.
--    The last success is in the outer scope again and finds the record of the second one.

found-again : asking 99 4 [] out-and-in five-six ≡
  yield (gives (1 , 5)) (yield (gives (1 , 6)) (yield (spent the-keys 3) (yield (spent a-record 3) (yield (gives (2 , 5)) (yield (gives (2 , 6))
  (yield (spent a-record 2) (yield (gives (3 , 5)) (yield (spent a-record 2) (yield (gives (4 , 6)) (yield (gives (5 , 5)) (yield (gives (5 , 6)) (done exhausted))))))))))))
found-again = refl

-- A key that comes again. The second time it's no split, and nothing is asked. The two records are for `b` each way.
repeated : Tree Nat
repeated = choice b (choice c (choice b (ret 1) (ret 2)) (ret 3)) (choice b (ret 4) (ret 5))

comes-again : asking 99 4 [] repeated five-six ≡
  yield (gives (1 , 5)) (yield (spent the-keys 3) (yield (spent a-record 2) (yield (gives (3 , 5)) (yield (spent a-record 2) (yield (gives (5 , 6)) (done exhausted))))))
comes-again = refl

-- The caller has decided `b`, and an older decision on it is shadowed. So `b` is no key of the reached part. The keys and the one record cost two
-- visits each.
shadowed : asking 99 4 ((b , true) ∷ (b , false) ∷ []) out-and-in five-six ≡
  yield (gives (1 , 6)) (yield (spent the-keys 2) (yield (spent a-record 2) (yield (gives (2 , 6)) (yield (gives (4 , 6)) (yield (gives (5 , 6)) (done exhausted))))))
shadowed = refl

-- No credit: nothing is prepared, and the pairs are the same. One visit short of the keys: the two that were made are paid.
no-credit : asking 0 3 [] one-two five-six ≡
  yield (gives (1 , 5)) (yield (gives (1 , 6)) (yield (spent nothing-more 0) (yield (gives (2 , 5)) (yield (gives (2 , 6)) (done exhausted)))))
no-credit = refl

one-short : asking 5 3 [] one-two five-six ≡
  yield (gives (1 , 5)) (yield (gives (1 , 6)) (yield (spent the-keys 3) (yield (spent nothing-more 2) (yield (gives (2 , 5)) (yield (gives (2 , 6)) (done exhausted))))))
one-short = refl

still-cut : results (asking 99 1 [] one-two five-six) ≡ done cut
still-cut = refl
