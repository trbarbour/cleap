{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37N, closed cases, computed by Agda: trees of small lists, and the two readers on CA35T's texts written by hand. Nobody imports this module.
module CA37N.Controls where

open import Kics.Base
open import CA22B.Text using (Symbol ; end)
open import CA32I.Controls using (fork)
import CA33I.Together as Several
open import CA34T.Controls using (all-answers ; at-0 ; at-1)
open import CA34T.Once using (Refusal ; unfit ; dangling ; encode ; decode)
open import CA35T.Canonical using (Fault ; refused ; other-form)
open import CA35T.Controls using (text ; first ; last)
open import CA36N.OnePass using (indexed)
open import CA37N.Places
open import CA37N.Quick
open import CA37N.Right using (steps)

------------------------------------------------------------------------
-- 1. The tree

five : List Nat
five = 10 ∷ 11 ∷ 12 ∷ 13 ∷ 14 ∷ []

the-tree : places five ≡ two 4 (two 2 (two 1 (one 10) (one 11)) (two 1 (one 12) (one 13))) (one 14)
the-tree = refl

found : (fetch (places five) 0 ≡ just 10) × ((fetch (places five) 3 ≡ just 13) × (fetch (places five) 4 ≡ just 14))
found = refl , refl , refl

nowhere-else : (fetch (places five) 5 ≡ nothing) × ((fetch (places five) 1000000000 ≡ nothing) × (fetch (places {Nat} []) 0 ≡ nothing))
nowhere-else = refl , refl , refl

-- Three joins to most entries and one to the last. Along the list it would be as many steps as the number says.
joins : (steps (places five) 0 ≡ 3) × (steps (places five) 4 ≡ 1)
joins = refl , refl

many : Nat → List Nat
many zero    = []
many (suc n) = n ∷ many n

joins-of-64 : (steps (places (many 64)) 63 ≡ 6) × (steps (places (many 65)) 0 ≡ 7)
joins-of-64 = refl , refl

------------------------------------------------------------------------
-- 2. The readers

Reply Answer : Set
Reply  = Refusal ⊎ List (Maybe (List (List Bool)))
Answer = Fault ⊎ List (Maybe (List (List Bool)))

lenient : Nat → List Symbol → Reply
lenient f = seen-quickly fork f [] (all-answers f)

strict : Nat → List Symbol → Answer
strict f = strictly-quickly fork f [] (all-answers f) indexed

opaque
  unfolding encode decode

  -- In the one form: a miss and a repeat
  taken : (lenient 5 (text (first ∷ last ∷ []) (1 ∷ 0 ∷ 2 ∷ 1 ∷ [])) ≡ inr (just at-0 ∷ nothing ∷ just at-1 ∷ just at-0 ∷ []))
        × (strict 5 (text (first ∷ last ∷ []) (1 ∷ 0 ∷ 2 ∷ 1 ∷ [])) ≡ inr (just at-0 ∷ nothing ∷ just at-1 ∷ just at-0 ∷ []))
  taken = refl , refl

  -- The references the other way round, and a place that nobody needs: another form, which only CA34T's reader takes
  reversed : (lenient 5 (text (first ∷ last ∷ first ∷ []) (2 ∷ 1 ∷ [])) ≡ inr (just at-1 ∷ just at-0 ∷ []))
           × (strict 5 (text (first ∷ last ∷ first ∷ []) (2 ∷ 1 ∷ [])) ≡ inl other-form)
  reversed = refl , refl

  -- Two references to no place, behind a fault of the form. The first one is named.
  late : (lenient 5 (text (first ∷ first ∷ []) (2 ∷ 1 ∷ 9 ∷ 4 ∷ [])) ≡ inl (dangling 8)) × (strict 5 (text (first ∷ first ∷ []) (2 ∷ 1 ∷ 9 ∷ 4 ∷ [])) ≡ inl (refused (dangling 8)))
  late = refl , refl

  -- All of that, and the text is for fuel 5
  other-run : (lenient 4 (text (first ∷ first ∷ []) (2 ∷ 9 ∷ [])) ≡ inl (unfit Several.other-run)) × (strict 4 (text (first ∷ first ∷ []) (2 ∷ 9 ∷ [])) ≡ inl (refused (unfit Several.other-run)))
  other-run = refl , refl

  malformed : (lenient 5 (end ∷ []) ≡ inl (unfit Several.malformed)) × (strict 5 (end ∷ []) ≡ inl (refused (unfit Several.malformed)))
  malformed = refl , refl
