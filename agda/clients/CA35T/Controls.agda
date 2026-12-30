{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35T, closed cases, each computed by Agda from texts written by hand: a place that nobody refers to, one that stands twice, places in
-- another order, a place that the request doesn't have, a reference to no place, and texts that have the one form already.
module CA35T.Controls where

open import Kics.Base
open import CA22B.Text using (Symbol ; end ; write)
open import CA32I.Controls using (fork ; fork-numbers)
import CA33I.Together as Several
open import CA34T.Controls using (all-answers ; at-0 ; at-1)
open import CA34T.Once
open import CA35T.Canonical

-- Places of CA32I's plan `fork`: its first one, its last one, and one that it doesn't have
first last foreign : List Nat
first   = 1 ∷ 1 ∷ 1 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ []
last    = 1 ∷ 1 ∷ 1 ∷ 1 ∷ 2 ∷ 1 ∷ 1 ∷ []
foreign = 0 ∷ 1 ∷ 1 ∷ []

number-of : {A : Set} → List A → Nat
number-of []       = 0
number-of (_ ∷ xs) = suc (number-of xs)

-- A text with fuel 5, these places and these references, in which 0 is a miss and 1 + i place i
text : List (List Nat) → List Nat → List Symbol
text zs is = write (3 ∷ (fork-numbers ++ 5 ∷ 0 ∷ number-of zs ∷ all zs))
  where
  all : List (List Nat) → List Nat
  all []       = number-of is ∷ is
  all (z ∷ zs) = z ++ all zs

read-by : (Refusal ⊎ List (Maybe (List (List Bool))) → Set) → List Symbol → Set
read-by P t = P (seen fork 5 [] (all-answers 5) t)

taken : List Symbol → Fault ⊎ List (Maybe (List (List Bool)))
taken = strictly fork 5 [] (all-answers 5)

opaque
  unfolding encode decode

  ----------------------------------------------------------------------
  -- 1. Accepted by CA34T's reader, and not in the one form

  -- Nobody refers to the last place.
  unused : (normalised (text (first ∷ last ∷ []) (1 ∷ 0 ∷ [])) ≡ text (first ∷ []) (1 ∷ 0 ∷ []))
         × read-by (_≡ inr (just at-0 ∷ nothing ∷ [])) (text (first ∷ last ∷ []) (1 ∷ 0 ∷ []))
         × (taken (text (first ∷ last ∷ []) (1 ∷ 0 ∷ [])) ≡ inl other-form)
  unused = refl , refl , refl

  -- The first place stands twice.
  double : (normalised (text (first ∷ last ∷ first ∷ []) (3 ∷ 2 ∷ 1 ∷ [])) ≡ text (first ∷ last ∷ []) (1 ∷ 2 ∷ 1 ∷ []))
         × read-by (_≡ inr (just at-0 ∷ just at-1 ∷ just at-0 ∷ [])) (text (first ∷ last ∷ first ∷ []) (3 ∷ 2 ∷ 1 ∷ []))
         × (taken (text (first ∷ last ∷ first ∷ []) (3 ∷ 2 ∷ 1 ∷ [])) ≡ inl other-form)
  double = refl , refl , refl

  -- Each once and all needed, but not in the order in which they are needed
  other-order : (normalised (text (first ∷ last ∷ []) (0 ∷ 2 ∷ 1 ∷ [])) ≡ text (last ∷ first ∷ []) (0 ∷ 1 ∷ 2 ∷ []))
              × read-by (_≡ inr (nothing ∷ just at-1 ∷ just at-0 ∷ [])) (text (first ∷ last ∷ []) (0 ∷ 2 ∷ 1 ∷ []))
              × (taken (text (first ∷ last ∷ []) (0 ∷ 2 ∷ 1 ∷ [])) ≡ inl other-form)
  other-order = refl , refl , refl

  -- The smallest ones: one place without any reference, and with a miss alone
  only-unused : (normalised (text (first ∷ []) []) ≡ text [] []) × (normalised (text (first ∷ []) (0 ∷ [])) ≡ text [] (0 ∷ []))
  only-unused = refl , refl

  -- The normaliser knows no request. A place that this one doesn't have is kept, once, and CA34T's reader says so for each number.
  kept-foreign : (normalised (text (first ∷ foreign ∷ foreign ∷ []) (3 ∷ 1 ∷ 2 ∷ [])) ≡ text (foreign ∷ first ∷ []) (1 ∷ 2 ∷ 1 ∷ []))
               × (seen fork 5 [] (λ { nothing → false ; (just _) → true }) (text (first ∷ foreign ∷ foreign ∷ []) (3 ∷ 1 ∷ 2 ∷ [])) ≡ inr (just false ∷ just true ∷ just false ∷ []))
  kept-foreign = refl , refl

  ----------------------------------------------------------------------
  -- 2. Left as it is

  -- Two that have the one form. They have the same places and other references.
  in-form : (normalised (text (first ∷ last ∷ []) (1 ∷ 0 ∷ 2 ∷ 1 ∷ [])) ≡ text (first ∷ last ∷ []) (1 ∷ 0 ∷ 2 ∷ 1 ∷ []))
          × (normalised (text (first ∷ last ∷ []) (1 ∷ 2 ∷ [])) ≡ text (first ∷ last ∷ []) (1 ∷ 2 ∷ []))
          × (taken (text (first ∷ last ∷ []) (1 ∷ 0 ∷ 2 ∷ 1 ∷ [])) ≡ inr (just at-0 ∷ nothing ∷ just at-1 ∷ just at-0 ∷ []))
          × (normalised (text [] []) ≡ text [] [])
  in-form = refl , refl , refl , refl

  -- A reference to no place. The text isn't repaired, also where a place stands twice, and both readers name the same one.
  nowhere : (normalised (text (first ∷ first ∷ []) (2 ∷ 3 ∷ [])) ≡ text (first ∷ first ∷ []) (2 ∷ 3 ∷ []))
          × read-by (_≡ inl (dangling 2)) (text (first ∷ first ∷ []) (2 ∷ 3 ∷ [])) × (taken (text (first ∷ first ∷ []) (2 ∷ 3 ∷ [])) ≡ inl (refused (dangling 2)))
  nowhere = refl , refl , refl

  -- Something behind the text
  malformed : (normalised (text (first ∷ last ∷ []) (1 ∷ []) ++ (end ∷ [])) ≡ text (first ∷ last ∷ []) (1 ∷ []) ++ (end ∷ []))
            × (taken (text (first ∷ last ∷ []) (1 ∷ []) ++ (end ∷ [])) ≡ inl (refused (unfit Several.malformed)))
  malformed = refl , refl
