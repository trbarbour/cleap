{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32B, closed cases. The results are written by hand.
module CA32B.Controls where

open import Kics.Base
open import Kics.Runtime
open import CA31A.Stock using (ask-fit; ask-joined; ask-heavy)
open import CA31A.Charge using (ask-charged)
open import CA32B.Dispatch

------------------------------------------------------------------------
-- 1. A run of 6 from up to 6 short pieces and 2 long ones. A long piece takes 3 + q.

charges : (ask-any 9 6 6 2 0 8 ≡ outcome ((6 , 0) ∷ (3 , 1) ∷ (0 , 2) ∷ []) exhausted)
        × (ask-any 9 6 6 2 1 8 ≡ outcome ((6 , 0) ∷ (2 , 1) ∷ []) exhausted)
        × (ask-any 9 6 6 2 2 8 ≡ outcome ((6 , 0) ∷ (1 , 1) ∷ []) exhausted)
        × (ask-any 9 6 6 2 3 8 ≡ outcome ((6 , 0) ∷ (0 , 1) ∷ []) exhausted)
        × (ask-any 9 6 6 2 4 8 ≡ outcome ((6 , 0) ∷ []) exhausted)
charges = refl , refl , refl , refl , refl

-- One question less and the call is cut, dispatched or not. A budget of 0 changes nothing.
short-of-fuel : (ask-any 9 6 6 2 1 7 ≡ outcome ((6 , 0) ∷ (2 , 1) ∷ []) cut) × (ask-any 0 6 6 2 1 7 ≡ outcome ((6 , 0) ∷ (2 , 1) ∷ []) cut)
              × (ask-any 9 6 6 2 3 7 ≡ outcome ((6 , 0) ∷ []) cut)
short-of-fuel = refl , refl , refl

-- No pieces at all
nothing-drawn : (ask-any 9 0 0 0 1 0 ≡ outcome ((0 , 0) ∷ []) exhausted) × (ask-any 9 1 0 0 1 0 ≡ outcome [] exhausted)
nothing-drawn = refl , refl

------------------------------------------------------------------------
-- 2. A caller that sends a charge to the wrong offer. Zero long pieces hide the mistake.

off-by-one : (k t b c q fuel : Nat) → Outcome (Nat × Nat)
off-by-one k t b c 1 fuel = ask-heavy k t b c fuel
off-by-one k t b c q fuel = ask-any k t b c q fuel

wrong-charge : (off-by-one 9 4 0 1 1 1 ≡ outcome [] exhausted) × (ask-any 9 4 0 1 1 1 ≡ outcome ((0 , 1) ∷ []) exhausted)
wrong-charge = refl , refl

hidden : off-by-one 9 4 4 0 1 4 ≡ ask-any 9 4 4 0 1 4
hidden = refl

-- So the two programs have no agreement at every fuel.
no-agreement : ((k t b c q fuel : Nat) → off-by-one k t b c q fuel ≡ ask-charged t b c q fuel) → ⊥
no-agreement h with h 9 4 0 1 1 1
... | ()

------------------------------------------------------------------------
-- 3. Preset decisions, by the keys of the two draws

private
  x-keys y-keys : Decisions
  x-keys = answer (keys for-x 6)
    where
    -- "not six", and nothing about the rest
    answer : List ID → Decisions
    answer []      = []
    answer (i ∷ _) = (i , true) ∷ []
  y-keys = second (keys for-y 2)
    where
    -- "if not two, then one": decided before its question comes up
    second : List ID → Decisions
    second (_ ∷ i ∷ _) = (i , false) ∷ []
    second _           = []

-- The rest of x's questions stays open, and one question of y is saved.
preset : (ask-any-after 9 6 6 2 1 7 x-keys ≡ outcome ((2 , 1) ∷ []) exhausted)
       × (ask-any-after 9 6 6 2 3 7 x-keys ≡ outcome ((0 , 1) ∷ []) exhausted)
       × (ask-any-after 9 6 6 2 1 7 y-keys ≡ outcome ((2 , 1) ∷ []) exhausted)
       × (ask-any-after 9 6 6 2 3 7 y-keys ≡ outcome ((0 , 1) ∷ []) exhausted)
preset = refl , refl , refl , refl

-- A decision about another place says nothing about this problem.
elsewhere : (ask-any-after 9 6 6 2 1 8 ((left [] , true) ∷ []) ≡ ask-any 9 6 6 2 1 8) × (ask-any-after 9 6 6 2 3 8 ((left [] , true) ∷ []) ≡ ask-any 9 6 6 2 3 8)
elsewhere = refl , refl
