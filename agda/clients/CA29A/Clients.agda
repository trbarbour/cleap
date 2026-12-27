{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29A, two clients of the one rule: CA11H's `change` and CA19F's `bundle`. The second
-- has its target in the middle, a draw that depends on another draw, and one count that it
-- uses three times. The certificates speak of what those two steps run themselves.
module CA29A.Clients where

open import Kics.Base
open import Kics.Runtime
open import Kics.Examples using (upToᴱ; +ᴱ)
open import Link.Derive using (derive; Certificates)
open import Link.Places using (TranslatesFor)
open import Meaning.Demand hiding (join)
open import Search.Certificate
open import Search.Programs using (numᴸ)
open import Translated using (upToᵗ; +ᵗ)
open import CA11H.Workload using (changeᴸ; changeᴱ; minusᴱ; settledᴱ; tied) renaming (tree to change-tree; result to change-result)
open import CA11H.Linked using (changeᵗ; minusᵗ; settledᵗ) renaming (source-of to change-source)
open import CA19F.Package using (tree)
open import CA19F.Queries using (bundle; bundleᴸ; bundleᴱ; R-bundle; bundle-offer)
open import CA29A.Call

------------------------------------------------------------------------
-- The coins. CA11H has the translation already, and its own copy of the rule isn't used.

module Change = Called changeᴱ changeᴸ

change-certified : (t b c fuel : Nat) → Certificate {nat ⊗ nat} (change-source tied t b c) (change-tree tied t b c) fuel (change-result tied t b c fuel)
change-certified = Change.certified changeᵗ

------------------------------------------------------------------------
-- The bundle. CA19F left this certificate open. Specific to it are the names of its term and
-- its program, and which certificates its body needs.

bundleᵗ : TranslatesFor R-bundle bundle
bundleᵗ = derive ((quote upToᴱ , quote upToᵗ) ∷ (quote +ᴱ , quote +ᵗ) ∷ (quote minusᴱ , quote minusᵗ) ∷ (quote settledᴱ , quote settledᵗ) ∷ []) R-bundle bundle

module Bundle = Called bundleᴱ bundleᴸ

-- What CA19F's package searches for these three numbers
bundle-tree : (b t c : Nat) → Tree (Nat × Nat)
bundle-tree b t c = tree bundle-offer (left []) (((tt , numᴸ b) , numᴸ t) , numᴸ c)

bundle-certified : (b t c fuel : Nat) → Certificate {nat ⊗ nat} (Bundle.source-of b t c) (bundle-tree b t c) fuel (search fuel [] (bundle-tree b t c))
bundle-certified = Bundle.certified bundleᵗ
