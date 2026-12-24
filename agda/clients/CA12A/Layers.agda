{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12A, the program: a search that returns the answers of price 0, then those
-- of price 1, and so on. It keeps one layer, the subtrees whose path has the current
-- price, and makes the next one from it. The root isn't looked at again, and nothing
-- is sorted. What the budget leaves is kept, and the search can go on from it.
module CA12A.Layers where

open import Kics.Base
open import Kics.Runtime

infixr 5 _⟫_

-- A subtree that waits, with the decisions of its own path.
record Item (A : Set) : Set where
  constructor item
  field
    decisions : Decisions
    subtree   : Tree A
open Item public

Layer : Set → Set
Layer A = List (Item A)

-- What stands at the end of the choices that are already decided.
data Stage (A : Set) : Set where
  answer : A → Stage A
  dead   : Stage A
  opened : Decisions → ID → Tree A → Tree A → Stage A

settle  : {A : Set} → Decisions → Tree A → Stage A
settleC : {A : Set} → Maybe Bool → Decisions → ID → Tree A → Tree A → Stage A
settle δ (ret v)        = answer v
settle δ (choice i l r) = settleC (decided i δ) δ i l r
settle δ fail           = dead
settleC (just false) δ i l r = settle δ l
settleC (just true)  δ i l r = settle δ r
settleC nothing      δ i l r = opened δ i l r

-- Answers found, and the subtrees that would cost one more.
record State (A : Set) : Set where
  constructor state
  field
    found   : List A
    waiting : Layer A
open State public

_⟫_ : {A : Set} → State A → State A → State A
s ⟫ r = state (found s ++ found r) (waiting s ++ waiting r)

-- An open choice sends both sides to the next layer, each with its own decision.
staged : {A : Set} → Stage A → State A
staged (answer v)       = state (v ∷ []) []
staged dead             = state [] []
staged (opened δ i l r) = state [] (item ((i , false) ∷ δ) l ∷ item ((i , true) ∷ δ) r ∷ [])

-- One layer, from the left. This is the rule for ties.
sweep : {A : Set} → Layer A → State A
sweep []             = state [] []
sweep (item δ t ∷ F) = staged (settle δ t) ⟫ sweep F

-- The layers from here up to `f` more. It stops where nothing waits.
layers : {A : Set} → Nat → Layer A → State A
layers f       []          = state [] []
layers zero    F@(_ ∷ _)   = sweep F
layers (suc f) F@(_ ∷ _)   = shareᴸ (sweep F) λ s → shareᴸ (layers f (waiting s)) λ r → state (found s ++ found r) (waiting r)

-- To raise the budget later, by g + 1: go on from what waits.
resume : {A : Set} → Nat → State A → State A
resume g s = shareᴸ (layers g (waiting s)) λ r → state (found s ++ found r) (waiting r)

finished : {A : Set} → Layer A → Status
finished []      = exhausted
finished (_ ∷ _) = cut

start : {A : Set} → Decisions → Tree A → Layer A
start δ t = item δ t ∷ []

ranked : {A : Set} → Nat → Decisions → Tree A → Outcome A
ranked f δ t = shareᴸ (layers f (start δ t)) λ s → outcome (found s) (finished (waiting s))
