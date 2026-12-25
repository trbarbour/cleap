{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12F, part 6. A match in the middle one of three arguments. The generator lifts and
-- certifies it, and the existing rule for recursion proves its translation, by hand as for
-- every match. For its callers it is then a function like any other.
module CA12F.Matched where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime
open import Kics.Examples hiding (one)
open import Meaning.Demand using (here; there)
open import Meaning.Answers using (results)
open import Link.Certify hiding (empty)
open import Link.Statement using (AgreesFor)
open import Link.Translate using (nowhere; sucᵗ; varᵗ)
open import Link.Correct using (closed-correct)
open import Link.Places using (TranslatesFor; var⁺; rec⁺)
open import Link.Derive using (derive)
open import Coverage using (known)

middle : Nat → Nat → Nat → Nat
middle a zero    c = c
middle a (suc n) c = suc (suc a)

-- One coin is matched, and read again by either arm.
sharedMiddle : Nat
sharedMiddle = bind x ⇐ coin inn middle x x (suc x)

unquoteDecl middleᴸ middleᴱ R-middle = certify links (quote middle) middleᴸ middleᴱ R-middle
unquoteDecl sharedMiddleᴸ sharedMiddleᴱ R-sharedMiddle = certify R-middle (quote sharedMiddle) sharedMiddleᴸ sharedMiddleᴱ R-sharedMiddle

middleᵗ : TranslatesFor R-sharedMiddle middle
middleᵗ s = rec⁺ s (λ { s n (((_ , a) , _) , c) → middleᴸ s a n c }) (there here) (false ∷ []) (λ _ → nowhere)
  record { at-zero = λ _ _ → refl ; at-suc = λ _ _ _ → refl ; at-choice = λ _ _ _ _ _ → refl ; at-fail = λ _ _ → refl }
  (λ s → var⁺ s here) (λ s → sucᵗ (λ _ → refl) (sucᵗ (λ _ → refl) (varᵗ (there (there (there (there here)))) λ _ → refl)))
  (λ s i ()) (λ s i _ ())

sharedMiddleᵗ : TranslatesFor R-sharedMiddle sharedMiddle
sharedMiddleᵗ = derive ((quote middleᴱ , quote middleᵗ) ∷ known) R-sharedMiddle sharedMiddle

agree-middle : AgreesFor R-sharedMiddle sharedMiddle
agree-middle = closed-correct sharedMiddleᴸ (sharedMiddleᵗ [])

middle-answers : (results sharedMiddleᴱ ≡ 1 ∷ 3 ∷ []) × (search 9 [] (observeNat (sharedMiddleᴸ [])) ≡ outcome (1 ∷ 3 ∷ []) exhausted)
middle-answers = refl , refl
