{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11H, a control: what the link to the source does NOT say. Here subtraction
-- stops at 0 instead of failing, so that too much money is accepted. The generator and
-- the link accept that, as they should: the program does what is written. Only a
-- statement of the intention, as `Pays` in CA11H.Exact, tells the two queries apart.
module CA11H.Lenient where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime
open import Kics.Supplies using (sides; below-left)
open import Kics.Examples
open import Kics.Types
open import Link.Certify
open import Link.Places
open import Link.Statement using (AgreesFor)
open import Link.Correct using (closed-correct)
open import Link.Derive using (derive)
open import Link.Translate
open import Kics.Bag using (from)
open import Meaning.Demand using (_yields_; nat; _⊗_; var; here; there)
open import Search.UpTo using (numᵗ)
open import Translated using (upToᵗ; +ᵗ)
open import CA11H.Workload
open import CA11H.Linked using (settledᵗ)

cutOff : Nat → Nat
cutOff zero    = 0
cutOff (suc n) = n

monus : Nat → Nat → Nat
monus m zero    = m
monus m (suc n) = cutOff (monus m n)

-- Nothing is owed, and one coin is there.
lenient : Pair
lenient = bind x ⇐ upTo 1 inn (bind y ⇐ upTo 0 inn settled (monus 0 (x + (y + y))) (pair x y))

unquoteDecl cutOffᴸ cutOffᴱ R-cutOff = certify coin-links (quote cutOff) cutOffᴸ cutOffᴱ R-cutOff
unquoteDecl monusᴸ monusᴱ R-monus = certify R-cutOff (quote monus) monusᴸ monusᴱ R-monus
unquoteDecl lenientᴸ lenientᴱ R-lenient = certify R-monus (quote lenient) lenientᴸ lenientᴱ R-lenient

cutOffᵗ : TranslatesFor R-lenient cutOff
cutOffᵗ s = rec⁺ s (λ s n _ → cutOffᴸ s n) here (false ∷ []) (λ _ → nowhere)
  record { at-zero = λ _ _ → refl ; at-suc = λ _ _ _ → refl ; at-choice = λ _ _ _ _ _ → refl ; at-fail = λ _ _ → refl }
  zero⁺ (λ s → varᵗ (there here) λ _ → refl) (λ s i ()) (λ s i _ ())

monusᵗ : TranslatesFor R-lenient monus
monusᵗ s = rec⁺ s (λ { s n ((_ , m) , _) → monusᴸ s m n }) here (false ∷ false ∷ true ∷ []) (λ s → below (left s))
  record { at-zero = λ _ _ → refl ; at-suc = λ _ _ _ → refl ; at-choice = λ _ _ _ _ _ → refl ; at-fail = λ _ _ → refl }
  (λ s → var⁺ s (there here))
  (λ s → inᵗ (λ { i (inl (inl ())) ; i (inl (inr ())) ; i (inr b) → b })
    (callᵗ (λ _ → refl) (_▹ᵗ_ {apart = λ i ()} εᵗ (varᵗ here λ _ → refl)) (cutOffᵗ (left s)) λ { i (inl ()) ; i (inr ()) }))
  (λ s i → below-left s) (λ s i a b → sides [] (false ∷ false ∷ []) s i b a)

lenientᵗ : TranslatesFor R-lenient lenient
lenientᵗ = derive ((quote upToᴱ , quote upToᵗ) ∷ (quote +ᴱ , quote +ᵗ) ∷ (quote monusᴱ , quote monusᵗ) ∷ (quote settledᴱ , quote settledᵗ) ∷ []) R-lenient lenient

agrees : AgreesFor R-lenient lenient
agrees = closed-correct lenientᴸ (lenientᵗ [])

-- Both the program and the source pay 0 with a coin of 1, where `change` doesn't.
overpaid : search 1 [] (observePair (lenientᴸ [])) ≡ outcome ((1 , 0) ∷ (0 , 0) ∷ []) exhausted
overpaid = refl

exact-change : result tied 0 1 0 1 ≡ outcome ((0 , 0) ∷ []) exhausted
exact-change = refl
