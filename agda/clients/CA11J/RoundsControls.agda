{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11J, the control for the search by rounds, on a program that finds answers twice
-- and at different prices. Two independent `upTo 2` have (2,0) at price 3 once and at price
-- 4 twice. In the order of the tree the cheap one comes last of the three. The lists here
-- are written by hand, from the price of each answer and its place in the tree.
module CA11J.RoundsControls where

open import Kics.Base
open import Kics.Runtime
open import CA10J.Linked
open import CA11D.Maps
open import CA11J.Controls using (draws)
open import CA11J.Engines using (reference; search-by)
open import CA11J.Rounds
open import CA11J.RoundsCertified

private
  plenty : Nat
  plenty = 100

  one-then-failure : Tree Nat
  one-then-failure = choice [] (ret 7) fail

-- How many answers stand before one.
before : {A : Set} {v : A} (xs : List A) → v ∈ xs → Nat
before (x ∷ xs) (inl _) = 0
before (x ∷ xs) (inr m) = suc (before xs m)

opaque
  unfolding more-is

  -- Cheapest first: two answers at price 3, and then those of price 4.
  cheapest : by-rounds-given draws 0 (2 answers-within plenty ∷ []) ≡ outcome ((2 , 2) ∷ (2 , 0) ∷ []) cut
  cheapest = refl

  then-more : by-rounds-given draws 0 (2 answers-within plenty ∷ 3 answers-within plenty ∷ []) ≡ outcome ((2 , 2) ∷ (2 , 0) ∷ (2 , 1) ∷ (2 , 0) ∷ (2 , 1) ∷ []) cut
  then-more = refl

  -- One request for all is the same as several.
  at-once : answers (by-rounds-given draws 0 (5 answers-within plenty ∷ [])) ≡ answers (by-rounds-given draws 0 (2 answers-within plenty ∷ 3 answers-within plenty ∷ []))
  at-once = refl

  -- A quota that is spent gives fewer, and says `cut`. Nothing is lost by it.
  impatient : by-rounds-given draws 0 (2 answers-within 5 ∷ []) ≡ outcome [] cut
  impatient = refl
  patient : answers (by-rounds-given draws 0 (2 answers-within 5 ∷ 2 answers-within plenty ∷ [])) ≡ answers (by-rounds-given draws 0 (2 answers-within plenty ∷ []))
  patient = refl

  -- No quota, no transition: such a request never gets anywhere, however often it is made.
  idle : serve (1 answers-within 0 ∷ 1 answers-within 0 ∷ []) (by-rounds 0 (ret 7)) ≡ ([] , by-rounds 0 (ret 7))
  idle = refl

  -- `cut` doesn't say that an answer is missing. The first request gives the only answer and
  -- stops, with a failure still unread. The next one gives nothing, and says `exhausted`.
  complete-but-cut : given (1 answers-within plenty ∷ []) (by-rounds 1 one-then-failure) ≡ outcome (7 ∷ []) cut
  complete-but-cut = refl
  seen-to-be-complete : given (1 answers-within plenty ∷ 1 answers-within plenty ∷ []) (by-rounds 1 one-then-failure) ≡ outcome (7 ∷ []) exhausted
  seen-to-be-complete = refl

  -- With a first limit that is high enough the order is the engines'.
  depth-first : by-rounds-given draws 5 (plenty answers-within plenty ∷ []) ≡ search-by reference 5 (shape draws)
  depth-first = refl

  ----------------------------------------------------------------------
  -- The second answer given is a (2,0), and there are three of them in the engine's list, at
  -- the third, the fifth and the sixth position. The one of price 3 is the sixth.

  cheap : (2 , 0) ∈ answers (by-rounds-given draws 0 (2 answers-within plenty ∷ []))
  cheap = inr (inl refl)

  its-place : before (answers (search-by reference 5 (shape draws))) (move (to-engine draws 0 (2 answers-within plenty ∷ []) reference 5 tt) cheap) ≡ 5
  its-place = refl
