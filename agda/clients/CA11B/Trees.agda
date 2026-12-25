{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11B, the workload. The shapes put a cheap side beside an expensive one. Every
-- choice is named by its supply, split as the generator splits it, so that no choice on
-- a path has been decided before, and names share their ends as generated ones do.
-- `CA10F.Workload`'s generated programs are measured beside them.
module CA11B.Trees where

open import Kics.Base
open import Kics.Runtime
open import CA10D.Workloads using (bushy)

-- 2^d leaves, and no answer at any of them.
barren : Nat → Supply → Tree Nat
barren zero    s = fail
barren (suc d) s = choice (ident s) (barren d (left s)) (barren d (right s))

-- `k` choices, one below the left side of the other. Less fuel than that is a cut, on
-- the leftmost path, after at most `k` choices.
overrun : Nat → Supply → Tree Nat
overrun zero    s = ret 0
overrun (suc k) s = choice (ident s) (overrun k (left s)) fail

-- With fuel `suc d` each shape spends one unit at its root and has `d` left on each
-- side. The bushy and the barren sides need all of it.
data Shape : Set where
  full empty early late cut-left cut-right : Shape

grow : Shape → Nat → Tree Nat
grow full      d = bushy (suc d) 0 []
grow empty     d = barren (suc d) []
grow early     d = choice [] (ret 0) (bushy d 1 (right []))
grow late      d = choice [] (barren d (left [])) (ret 1)
grow cut-left  d = choice [] (overrun (suc d) (left [])) (bushy d 1 (right []))
grow cut-right d = choice [] (bushy d 1 (left [])) (overrun (suc d) (right []))

------------------------------------------------------------------------
-- The outcomes that the names promise

_ : search 3 [] (grow full 2) ≡ outcome (0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ 6 ∷ 7 ∷ []) exhausted
_ = refl

_ : search 3 [] (grow empty 2) ≡ outcome [] exhausted
_ = refl

_ : search 3 [] (grow early 2) ≡ outcome (0 ∷ 4 ∷ 5 ∷ 6 ∷ 7 ∷ []) exhausted
_ = refl

_ : search 3 [] (grow late 2) ≡ outcome (1 ∷ []) exhausted
_ = refl

-- One side is cut, and the other one is searched to its end.
_ : search 3 [] (grow cut-left 2) ≡ outcome (4 ∷ 5 ∷ 6 ∷ 7 ∷ []) cut
_ = refl

_ : search 3 [] (grow cut-right 2) ≡ outcome (4 ∷ 5 ∷ 6 ∷ 7 ∷ []) cut
_ = refl

_ : status (search 2 [] (bushy 2 1 (right []))) ≡ exhausted
_ = refl
