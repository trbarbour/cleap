{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18D, closed cases with results written by hand, and two wrong accounts refuted.
module CA18D.Controls where

open import Kics.Base
open import Kics.Bag using (_≅_ ; cong)
open import Kics.Runtime
open import CA14C.Program
open import CA18D.Word
open import CA18D.Paths
open import CA18D.Order
open import CA18D.Keyed

a b : ID
a = false ∷ []
b = true ∷ []

row : {n : Nat} → Bits n → Bits n
row ρ = ρ

⟨_,_⟩ : Bool → Bool → Bits 2
⟨ p , q ⟩ = p , q , tt
⟦_,_,_⟧ : Bool → Bool → Bool → Bits 3
⟦ p , q , r ⟧ = p , q , r , tt

x y : Term 2
x = var (inl tt)
y = var (inr (inl tt))

------------------------------------------------------------------------
-- 1. The empty word. One row, and no fuel, whatever was decided.

empty-word : (need 0 ((a , true) ∷ []) tt ≡ 0) × (search 0 ((a , true) ∷ []) (program 0 tt [] row) ≡ outcome (tt ∷ []) exhausted)
empty-word = refl , refl

------------------------------------------------------------------------
-- 2. Every key decided before. No draw costs anything, and one row is left.

both-decided : Decisions
both-decided = (b , false) ∷ (a , true) ∷ []

all-preset : (need 3 both-decided (a , b , a , tt) ≡ 0)
           × (search 0 both-decided (program 3 (a , b , a , tt) [] row) ≡ outcome (⟦ true , false , true ⟧ ∷ []) exhausted)
all-preset = refl , refl

-- The latest decision on a key counts, as in the search.
later-wins : search 0 ((a , true) ∷ (a , false) ∷ []) (program 2 (a , a , tt) [] row) ≡ outcome (⟨ true , true ⟩ ∷ []) exhausted
later-wins = refl

------------------------------------------------------------------------
-- 3. A guard in conflict with a decision, or with a repetition

-- The conjunction has models, and none of them is consistent.
against-decision : (models 2 (x ≐ bit true ∷ []) ≡ ⟨ true , false ⟩ ∷ ⟨ true , true ⟩ ∷ [])
                 × (consistent-models 2 ((a , false) ∷ []) (a , b , tt) (x ≐ bit true ∷ []) ≡ [])
                 × (search 1 ((a , false) ∷ []) (program 2 (a , b , tt) (x ≐ bit true ∷ []) row) ≡ outcome [] exhausted)
against-decision = refl , refl , refl

against-repetition : (models 2 (x ≠ y ∷ []) ≡ ⟨ false , true ⟩ ∷ ⟨ true , false ⟩ ∷ [])
                   × (search 1 [] (program 2 (a , a , tt) (x ≠ y ∷ []) row) ≡ outcome [] exhausted)
                   × (search 0 [] (program 2 (a , a , tt) (x ≠ y ∷ []) row) ≡ outcome [] cut)
against-repetition = refl , refl , refl

------------------------------------------------------------------------
-- 4. The two keys in the other order. Three positions, two units.

forth back : Keys 3
forth = a , b , a , tt
back  = b , a , b , tt

first-seen : (open-keys 3 (shut []) forth ≡ a ∷ b ∷ []) × (open-keys 3 (shut []) back ≡ b ∷ a ∷ [])
first-seen = refl , refl

-- The rows of positions are the same list for both words.
both-words : (search 2 [] (program 3 forth [] row) ≡ outcome (⟦ false , false , false ⟧ ∷ ⟦ false , true , false ⟧ ∷ ⟦ true , false , true ⟧ ∷ ⟦ true , true , true ⟧ ∷ []) exhausted)
           × (search 2 [] (program 3 back  [] row) ≡ outcome (⟦ false , false , false ⟧ ∷ ⟦ false , true , false ⟧ ∷ ⟦ true , false , true ⟧ ∷ ⟦ true , true , true ⟧ ∷ []) exhausted)
both-words = refl , refl

-- With `a` first in both, the second word is listed in another order, which isn't rising.
by-name : Keys 3 → List (Bits 3)
by-name ks = map (λ σ → values 3 (assign (a ∷ b ∷ []) σ) ks) (rows 2)
by-name-lists : (by-name forth ≡ fitting 3 [] forth)
              × (by-name back ≡ ⟦ false , false , false ⟧ ∷ ⟦ true , false , true ⟧ ∷ ⟦ false , true , false ⟧ ∷ ⟦ true , true , true ⟧ ∷ [])
by-name-lists = refl , refl
by-name-falls : Rising 3 (by-name back) → ⊥
by-name-falls (_ , ((inl (() , _)) , _) , _)
by-name-falls (_ , ((inr (() , _)) , _) , _)

------------------------------------------------------------------------
-- 5. One unit short

one-short : (need 3 [] back ≡ 2) × (search 1 [] (program 3 back [] row) ≡ outcome [] cut)
one-short = refl , refl
-- With one of the two keys decided, that unit is enough.
one-decided : (need 3 ((a , true) ∷ []) back ≡ 1)
            × (search 1 ((a , true) ∷ []) (program 3 back [] row) ≡ outcome (⟦ false , true , false ⟧ ∷ ⟦ true , true , true ⟧ ∷ []) exhausted)
one-decided = refl , refl

------------------------------------------------------------------------
-- 6. Two wrong accounts, each wrong in one respect

-- One unit for each position
CutBelowLength : Set
CutBelowLength = (n f : Nat) (δ : Decisions) (ks : Keys n) → suc f ≤ n → search f δ (program n ks [] row) ≡ outcome [] cut
not-by-length : CutBelowLength → ⊥
not-by-length c with c 2 1 [] (a , a , tt) tt
... | ()

-- The rows keep to the decisions, and positions with one key may differ.
AliasForgotten : Set
AliasForgotten = (n : Nat) (δ : Decisions) (ks : Keys n) → search n δ (program n ks [] row) ≡ outcome (select (presets n δ ks) (rows n)) exhausted
not-without-alias : AliasForgotten → ⊥
not-without-alias c with cong answers (c 2 [] (a , a , tt))
... | ()
-- On a decided key the decision alone already gives the equal bits.
alias-from-decision : select (presets 2 ((a , true) ∷ []) (a , a , tt)) (rows 2) ≡ fitting 2 ((a , true) ∷ []) (a , a , tt)
alias-from-decision = refl

------------------------------------------------------------------------
-- 7. A row with its path, and a row without one

its-path : Derivation [] (program 3 back [] row) ⟦ true , false , true ⟧
its-path = _≅_.from (row-path 3 [] back [] ⟦ true , false , true ⟧) (((tt , tt , tt , tt) , ((tt , refl , tt) , (tt , tt) , tt , tt)) , tt)
no-path : Derivation [] (program 3 back [] row) ⟦ true , false , false ⟧ → ⊥
no-path d with _≅_.to (row-path 3 [] back [] ⟦ true , false , false ⟧) d
... | (_ , (_ , () , _) , _) , _
