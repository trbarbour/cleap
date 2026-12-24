{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12A, closed trees whose results are written by hand, and two schedulers
-- that are each wrong in one respect.
module CA12A.Controls where

open import Kics.Base
open import Kics.Bag using (cong)
open import Kics.Runtime
open import CA11E.Controls using (a; b; again; sevens; barren; residue)
open import CA12A.Layers
open import CA12A.Work

c : ID
c = right []

------------------------------------------------------------------------
-- A deep success on the left, a shallow one on the right

deep : Tree Nat
deep = choice a (choice b (choice c (ret 1) fail) fail) (ret 2)

deep-ranked : ranked 3 [] deep ≡ outcome (2 ∷ 1 ∷ []) exhausted
deep-ranked = refl
deep-searched : search 3 [] deep ≡ outcome (1 ∷ 2 ∷ []) exhausted
deep-searched = refl

-- So the lists differ in general, also when both searches are exhausted.
lists-differ : ({t : Tree Nat} (f : Nat) → answers (ranked f [] t) ≡ answers (search f [] t)) → ⊥
lists-differ h = two-isn't-one (cong first (h {deep} 3))
  where
  first : List Nat → Nat
  first []      = 0
  first (x ∷ _) = x
  two-isn't-one : 2 ≡ 1 → ⊥
  two-isn't-one ()

-- With more budget the list grows at its end. The depth-first list doesn't.
deep-grows : (answers (ranked 2 [] deep) ≡ 2 ∷ []) × (answers (search 2 [] deep) ≡ 2 ∷ [])
deep-grows = refl , refl

-- The shallow answer is found after three nodes here, and after four depth first.
deep-look : (firstˡ 3 (start [] deep) ≡ (true , 3)) × (firstᴰ 3 [] deep ≡ (true , 4))
deep-look = refl , refl

-- A failing part on the left costs the depth-first search all of its nodes, 31 here.
failing : Nat → ID → Tree Nat
failing zero    i = fail
failing (suc n) i = choice i (failing n (left i)) (failing n (right i))

swamp : Tree Nat
swamp = choice a (failing 4 b) (ret 2)

swamp-look : (firstˡ 5 (start [] swamp) ≡ (true , 3)) × (firstᴰ 5 [] swamp ≡ (true , 33))
swamp-look = refl , refl

-- It isn't always the better one: with the success at the far left all layers above it come first.
left-spine : Tree Nat
left-spine = choice a (choice b (ret 1) (ret 2)) (choice c fail fail)

spine-look : (firstˡ 2 (start [] left-spine) ≡ (true , 4)) × (firstᴰ 2 [] left-spine ≡ (true , 3))
spine-look = refl , refl

------------------------------------------------------------------------
-- A shared key, a decided one, equal values, and failures

again-ranked : ranked 1 [] again ≡ outcome (0 ∷ 3 ∷ []) exhausted
again-ranked = refl
before-ranked : ranked 0 ((a , true) ∷ []) again ≡ outcome (3 ∷ []) exhausted
before-ranked = refl

sevens-ranked : (ranked 1 [] sevens ≡ outcome (7 ∷ []) cut) × (ranked 2 [] sevens ≡ outcome (7 ∷ 8 ∷ 7 ∷ []) exhausted)
sevens-ranked = refl , refl

barren-ranked : (ranked 0 [] barren ≡ outcome [] cut) × (ranked 1 [] barren ≡ outcome [] exhausted)
barren-ranked = refl , refl

-- Every success is there, and the evidence of what is left is two subtrees. Both fail.
residue-left : layers 1 (start [] residue) ≡ state (7 ∷ []) (item ((b , false) ∷ (a , true) ∷ []) fail ∷ item ((b , true) ∷ (a , true) ∷ []) fail ∷ [])
residue-left = refl
residue-resumed : resume 0 (layers 1 (start [] residue)) ≡ state (7 ∷ []) []
residue-resumed = refl

------------------------------------------------------------------------
-- The same scheduler with another rule for an open choice

module Variant (send : Decisions → ID → Tree Nat → Tree Nat → Layer Nat) where

  stagedᵛ : Stage Nat → State Nat
  stagedᵛ (answer v)       = state (v ∷ []) []
  stagedᵛ dead             = state [] []
  stagedᵛ (opened δ i l r) = state [] (send δ i l r)

  sweepᵛ : Layer Nat → State Nat
  sweepᵛ []             = state [] []
  sweepᵛ (item δ t ∷ F) = stagedᵛ (settle δ t) ⟫ sweepᵛ F

  layersᵛ : Nat → Layer Nat → State Nat
  layersᵛ zero    F = sweepᵛ F
  layersᵛ (suc f) F = state (found (sweepᵛ F)) [] ⟫ layersᵛ f (waiting (sweepᵛ F))

  rankedᵛ : Nat → Tree Nat → List Nat
  rankedᵛ f t = found (layersᵛ f (start [] t))

-- Both sides are given the decision of the left one: an occurrence is lost and another is made up.
module Leaky = Variant (λ δ i l r → item ((i , false) ∷ δ) l ∷ item ((i , false) ∷ δ) r ∷ [])

leaky-again : Leaky.rankedᵛ 1 again ≡ 0 ∷ 2 ∷ []
leaky-again = refl

-- The right side goes first: the prices still don't decrease, and ties come the other way round.
module Turned = Variant (λ δ i l r → item ((i , true) ∷ δ) r ∷ item ((i , false) ∷ δ) l ∷ [])

turned-sevens : Turned.rankedᵛ 2 sevens ≡ 7 ∷ 7 ∷ 8 ∷ []
turned-sevens = refl
