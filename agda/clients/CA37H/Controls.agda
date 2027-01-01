{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37H, closed cases with numbers written by hand, on CA36S's families. No other module imports this one. Here `force` is plain application.
module CA37H.Controls where

open import Kics.Base
open import CA27F.Union using (joint ; tuples)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Limits ; from-to)
open import CA31R.Tight using (upper-first)
open import CA32D.Many using (if-gaining)
open import CA33F.Tail using (every)
open import CA36H.Carried using (glance)
open import CA36S.Controls using (module Two ; told)
open import CA36S.Kept using (Tally)
open import CA37H.Paced

plain : Force
plain x f = f x

-- CA36S's five blocks on two sides. The tenth solve finds the last pair empty, and that cuts the only part. The client looks at its own limits after each solve.
module P (amount : Amount) = Pacing plain if-gaining 0 joint tuples Two.family (each tuples Two.family) upper-first (just 0) amount

-- Limits, how many parts, and what is left of the credit, at each look
See : Set
See = Limits × Nat × Nat

how-many : {A : Set} → List A → Nat
how-many []       = 0
how-many (_ ∷ xs) = suc (how-many xs)

see : Two.Joined → See
see j@(Two.joined w left _) = Two.joined-limits j , how-many (Two.its-parts w) , left

at : Amount → Pace → List Nat → List See
at amount p credit = P.views amount see (every (λ a → a , glance) credit) (P.begin-going amount p [] 0)

lazily : List Nat → List See
lazily credit = lazy-views if-gaining 0 joint tuples Two.family (each tuples Two.family) upper-first (just 0) see (every (λ a → a , glance) credit) (Two.begin-joined [] 0)

-- What must be seen after 9, 10 and 13 solves: before the cut, just after it, and when nothing more is asked
before-and-after : List See
before-and-after = (from-to 20 24 , 1 , 0) ∷ (from-to 24 24 , 2 , 0) ∷ (from-to 24 24 , 2 , 3) ∷ []

------------------------------------------------------------------------
-- 1. The same at each look, before and after the cut, whatever is worked out ahead

as-it-was : lazily (9 ∷ 1 ∷ 3 ∷ []) ≡ before-and-after
as-it-was = refl

each-solve : (at shape (each-of 1) (9 ∷ 1 ∷ 3 ∷ []) ≡ before-and-after) × (at full (each-of 1) (9 ∷ 1 ∷ 3 ∷ []) ≡ before-and-after)
each-solve = refl , refl

-- With an interval of four the parts are one solve behind at the first look, and two at the second one, which sees the cut.
in-between : (at shape (each-of 4) (9 ∷ 1 ∷ 3 ∷ []) ≡ before-and-after) × (at full doubled (9 ∷ 1 ∷ 3 ∷ []) ≡ before-and-after)
in-between = refl , refl

-- One look in the end
at-the-end : (at full (each-of 1) (13 ∷ []) ≡ (from-to 24 24 , 2 , 3) ∷ []) × (lazily (13 ∷ []) ≡ (from-to 24 24 , 2 , 3) ∷ [])
at-the-end = refl , refl

------------------------------------------------------------------------
-- 2. When the parts are brought up to date

its-pace-after : Pace → Nat → Pace
its-pace-after p a = P.its-pace shape (P.run shape a p (Two.begin-watched [] 0))

-- With an interval of four: after three solves the next one is the turn, and after it four begin again.
on-time : (its-pace-after (each-of 4) 3 ≡ passing 0 3 false) × (its-pace-after (each-of 4) 4 ≡ passing 3 3 false)
on-time = refl , refl

-- After the solves 1, 3 and 7
at-doubled : (its-pace-after doubled 1 ≡ passing 1 1 true) × ((its-pace-after doubled 3 ≡ passing 3 3 true) × (its-pace-after doubled 7 ≡ passing 7 7 true))
at-doubled = refl , refl , refl
