{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28M, closed cases with results and payments written by hand.
module CA28M.Controls where

open import Kics.Base
open import Kics.Runtime
open import CA13A.Stream using (Stream ; yield ; done)
open import CA13I.Replay using (trace)
open import CA20L.Product using (pair)
open import CA23R.Routes using (tracing ; going-on)
open import CA25P.Controls using (one-two ; five-six ; reads-b ; late ; never)
open import CA25P.Scoped using (module Joining)
open import CA28M.Client
open import CA28M.Work

a b c d : ID
a = false ∷ false ∷ []
b = false ∷ true ∷ []
c = true ∷ false ∷ []
d = true ∷ true ∷ []

paying : Nat → Nat → Tree Nat → Tree Nat → Stream (Event (Nat × Nat))
paying budget n t u = Budgeted.bounded (going-on ret) budget n [] t u

------------------------------------------------------------------------
-- 1. `five-six` has three nodes: a split and two answers. Finding its key costs three, and so does the record.

enough : paying 6 3 one-two five-six ≡
  yield (gives (1 , 5)) (yield (gives (1 , 6)) (yield (spent the-keys 3) (yield (spent a-record 3) (yield (gives (2 , 5)) (yield (gives (2 , 6)) (done exhausted))))))
enough = refl

-- One visit is missing for the record. The two that were made are paid, and the success is searched.
one-too-few : paying 5 3 one-two five-six ≡
  yield (gives (1 , 5)) (yield (gives (1 , 6)) (yield (spent the-keys 3) (yield (spent nothing-more 2) (yield (gives (2 , 5)) (yield (gives (2 , 6)) (done exhausted))))))
one-too-few = refl

-- Not even the keys are found.
no-keys : paying 2 3 one-two five-six ≡
  yield (gives (1 , 5)) (yield (gives (1 , 6)) (yield (spent nothing-more 2) (yield (gives (2 , 5)) (yield (gives (2 , 6)) (done exhausted)))))
no-keys = refl

-- A single success needs nothing.
nothing-prepared : paying 9 3 (ret 1) five-six ≡ yield (gives (1 , 5)) (yield (gives (1 , 6)) (done exhausted))
nothing-prepared = refl

------------------------------------------------------------------------
-- 2. AN EXPENSIVE RECORD WITHOUT AN ANSWER. The second tree has seven nodes, and every way fails. There
--    are no rows to count, and the budget pays all the same.

all-fail : Tree Nat
all-fail = choice c (choice d fail fail) (choice d fail fail)

empty-record : paying 99 4 one-two all-fail ≡ yield (spent the-keys 7) (yield (spent a-record 7) (done exhausted))
empty-record = refl
empty-too-dear : paying 13 4 one-two all-fail ≡ yield (spent the-keys 7) (yield (spent nothing-more 6) (done exhausted))
empty-too-dear = refl

------------------------------------------------------------------------
-- 3. A CLIENT THAT ALWAYS FAILS. `late` reads the key of the second tree at the end, so each of its four
--    successes has a scope of its own. The key is decided there, and a record costs two visits. Without a
--    budget the last three would have one each.

failing : Nat → Stream (Event Nat)
failing budget = Budgeted.bounded (going-on never) budget 3 [] late five-six

all-three : failing 99 ≡ yield (spent the-keys 3) (yield (spent a-record 2) (yield (spent a-record 2) (yield (spent a-record 2) (done exhausted))))
all-three = refl
only-one : failing 6 ≡ yield (spent the-keys 3) (yield (spent a-record 2) (yield (spent nothing-more 1) (done exhausted)))
only-one = refl
totals : (total (failing 99) ≡ 9) × ((total (failing 6) ≡ 6) × (total (failing 0) ≡ 0))
totals = refl , refl , refl

------------------------------------------------------------------------
-- 4. A record is found again after a scope inside its own. The first tree decides `c`, which is no key of the
--    second one, then `b` on one side only. The third success is in the outer scope, and so is the second.

out-and-in : Tree Nat
out-and-in = choice a (choice c (ret 1) (ret 2)) (choice c (choice b (ret 3) (ret 4)) (ret 5))

found-again : paying 99 4 out-and-in five-six ≡
  yield (gives (1 , 5)) (yield (gives (1 , 6)) (yield (spent the-keys 3) (yield (spent a-record 3) (yield (gives (2 , 5)) (yield (gives (2 , 6))
  (yield (spent a-record 2) (yield (gives (3 , 5)) (yield (spent a-record 2) (yield (gives (4 , 6)) (yield (gives (5 , 5)) (yield (gives (5 , 6)) (done exhausted))))))))))))
found-again = refl

------------------------------------------------------------------------
-- 5. States, cuts and the caller's decisions, whatever the budget is

budgets : (Nat → Set) → Set
budgets P = P 0 × (P 4 × P 99)

own-states : budgets λ w → results (Budgeted.bounded tracing w 3 [] one-two five-six) ≡ Joining.in-scope tracing 3 [] one-two five-six
own-states = refl , refl , refl
still-cut : budgets λ w → results (paying w 1 one-two five-six) ≡ done cut
still-cut = refl , refl , refl
decided-before : budgets λ w → results (Budgeted.bounded tracing w 3 ((b , true) ∷ []) one-two five-six) ≡
  yield (trace (1 , 6) ((a , false) ∷ (b , true) ∷ []) 2) (yield (trace (2 , 6) ((a , true) ∷ (b , true) ∷ []) 2) (done exhausted))
decided-before = refl , refl , refl

------------------------------------------------------------------------
-- 6. Wrong: the purse is filled again for each record. Three records without an answer then cost three
--    times the budget that was meant for all.

refilled : Nat → Nat
refilled records = go records
  where
  each : Paid _ → Nat
  each (just (_ , left)) = 7
  each nothing           = 0
  go : Nat → Nat
  go zero    = 0
  go (suc k) = each (gather-within (λ _ x → x) 7 4 0 [] [] all-fail) + go k
over-budget : refilled 3 ≡ 21
over-budget = refl
