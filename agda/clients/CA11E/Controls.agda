{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11E, closed trees with prices written by hand, and what prices don't say.
module CA11E.Controls where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import CA10E.Fuel using (need)
open import CA11E.Price

a b : ID
a = []
b = left []

-- As if each choice on the path were paid for, met before or not.
depth  : {A : Set} {v : A} (δ : Decisions) (t : Tree A) → Derivation δ t v → Nat
depthC : {A : Set} {v : A} (d : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) → DerivationC d δ i l r v → Nat
depth δ (ret _)        d = zero
depth δ (choice i l r) d = suc (depthC (decided i δ) δ i l r d)
depthC (just false) δ i l r d       = depth δ l d
depthC (just true)  δ i l r d       = depth δ r d
depthC nothing      δ i l r (inl d) = depth ((i , false) ∷ δ) l d
depthC nothing      δ i l r (inr d) = depth ((i , true) ∷ δ) r d

------------------------------------------------------------------------
-- A key that is met again, and one that was decided before the search

again : Tree Nat
again = choice a (choice a (ret 0) (ret 1)) (choice a (ret 2) (ret 3))

again-price : (price {v = 0} [] again (inl refl) ≡ 1) × (price {v = 3} [] again (inr refl) ≡ 1)
again-price = refl , refl

again-1 : search 1 [] again ≡ outcome (0 ∷ 3 ∷ []) exhausted
again-1 = refl

before-price : price {v = 0} ((a , false) ∷ []) again refl ≡ 0
before-price = refl

before-0 : search 0 ((a , false) ∷ []) again ≡ outcome (0 ∷ []) exhausted
before-0 = refl

-- So the length of the path isn't the price: with it, this would not be returned at 1.
depth-is-too-much : ({v : Nat} (d : Derivation [] again v) → Σ (v ∈ answers (search 1 [] again)) (λ x → sound 1 [] again x ≡ d) → depth [] again d ≤ 1) → ⊥
depth-is-too-much h = h {v = 0} (inl refl) (inl refl , refl)

------------------------------------------------------------------------
-- Equal values, unequal prices: a price belongs to the occurrence

sevens : Tree Nat
sevens = choice a (ret 7) (choice b (ret 8) (ret 7))

near far : Derivation [] sevens 7
near = inl refl
far  = inr (inr refl)

near-far : (price [] sevens near ≡ 1) × (price [] sevens far ≡ 2)
near-far = refl , refl

sevens-1 : search 1 [] sevens ≡ outcome (7 ∷ []) cut
sevens-1 = refl
sevens-2 : search 2 [] sevens ≡ outcome (7 ∷ 8 ∷ 7 ∷ []) exhausted
sevens-2 = refl

-- No table from values to numbers is the price.
no-price-of-values : (g : Nat → Nat) → ({v : Nat} (d : Derivation [] sevens v) → price [] sevens d ≡ g v) → ⊥
no-price-of-values g h = different (trans (h near) (sym (h far)))
  where
  different : 1 ≡ 2 → ⊥
  different ()

-- At fuel 1 the value is there, and `far` isn't.
far-is-missing : Σ (7 ∈ answers (search 1 [] sevens)) (λ x → sound 1 [] sevens x ≡ far) → ⊥
far-is-missing r = returned→paid (searched-priced [] sevens) 1 far r
  where open import CA10E.Fuel using (searched)

------------------------------------------------------------------------
-- Failure has a cost for the tree and no price

barren : Tree Nat
barren = choice a fail fail

barren-has-none : (v : Nat) → Derivation [] barren v → ⊥
barren-has-none v (inl ())
barren-has-none v (inr ())

barren-need : (need [] barren ≡ 1) × (need {A = Nat} [] fail ≡ 0)
barren-need = refl , refl

barren-0 : search 0 [] barren ≡ outcome [] cut
barren-0 = refl
barren-1 : search 1 [] barren ≡ outcome [] exhausted
barren-1 = refl

-- All successes are there, and the status is still a cut: what is left fails. The
-- greatest price is 1 and the tree needs 2.
residue : Tree Nat
residue = choice a (ret 7) (choice b fail fail)

all-there : {v : Nat} (d : Derivation [] residue v) → price [] residue d ≤ 1
all-there (inl _)        = tt
all-there (inr (inl ()))
all-there (inr (inr ()))

residue-1 : search 1 [] residue ≡ outcome (7 ∷ []) cut
residue-1 = refl
residue-2 : search 2 [] residue ≡ outcome (7 ∷ []) exhausted
residue-2 = refl
residue-need : need [] residue ≡ 2
residue-need = refl

prices-dont-finish : ((t : Tree Nat) (f : Nat) → ({v : Nat} (d : Derivation [] t v) → price [] t d ≤ f) → Exhausted (status (search f [] t))) → ⊥
prices-dont-finish h = h residue 1 all-there
