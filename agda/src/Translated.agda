{-# OPTIONS --safe --cubical-compatible #-}

-- The rules of Link.Translate applied to what the generator has made, as asked for in
-- doc/REVIEW-CA4A.md. `TranslatesFor links f` takes the source term and the lifted
-- program of `f` from the registry. No proof here computes the answers of either
-- side. The answers at the end are written by hand, as a test.
module Translated where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Supplies using (own-left; own-right; below-left; below-right; sides; own)
open import Kics.Examples hiding (one)
open import Link.Statement
open import Link.Read
open import Link.Translate
open import Link.Correct
open import Link.Places
open import Meaning.Demand hiding (join)
open import Meaning.Answers using (results)

------------------------------------------------------------------------
-- Functions. One step of `_+_` chooses nothing.

+ᵗ : TranslatesFor links _+_
+ᵗ s = rec⁺ s (λ { s n (_ , m) → (s +ᴸ n) m }) (there here) (false ∷ false ∷ []) (λ _ → nowhere)
  record { at-zero = λ _ _ → refl ; at-suc = λ _ _ _ → refl ; at-choice = λ _ _ _ _ _ → refl ; at-fail = λ _ _ → refl }
  (λ s → var⁺ s here) (λ s → sucᵗ (λ _ → refl) (varᵗ here λ _ → refl)) (λ s i ()) (λ s i _ ())

coinᵗ : TranslatesFor links coin
coinᵗ s = choice⁺ s (zero⁺ (left s)) (suc⁺ (right s) (zero⁺ (left (right s))))

doubleᵗ : TranslatesFor links double
doubleᵗ s = call⁺ s (two-args⁺ (right s) (var⁺ (left (right s)) here) (var⁺ (left (right (right s))) here)) (+ᵗ (left s))

-- One step of `upTo` makes its own choice.
upToᵗ : TranslatesFor links upTo
upToᵗ s = rec⁺ s (λ s n _ → upToᴸ s n) here (false ∷ true ∷ []) at
  record { at-zero = λ _ _ → refl ; at-suc = λ _ _ _ → refl ; at-choice = λ _ _ _ _ _ → refl ; at-fail = λ _ _ → refl }
  zero⁺
  (λ s → inᵗ (λ { i (inl e) → e ; i (inr (inl ())) ; i (inr (inr ())) })
    (choiceᵗ (ident s) (λ _ → refl) (sucᵗ (λ _ → refl) (varᵗ (there here) λ _ → refl)) (varᵗ here λ _ → refl) (λ i _ ()) (λ i _ ())))
  (λ { s i refl → own s }) (λ { s i b refl → own-right s (below-left (right s) b) })

-- One step of `shared` binds the result of the next one and adds it to itself.
sharedᵗ : TranslatesFor links shared
sharedᵗ s = rec⁺ s (λ s n _ → sharedᴸ s n) here (false ∷ false ∷ []) (λ s → below (right s))
  record { at-zero = λ _ _ → refl ; at-suc = λ _ _ _ → refl ; at-choice = λ _ _ _ _ _ → refl ; at-fail = λ _ _ → refl }
  (λ s → call⁺ s (no-args⁺ (right s)) (coinᵗ (left s)))
  (λ s → inᵗ (λ { i (inl ()) ; i (inr b) → b })
    (bindᵗ (λ _ → refl) (varᵗ here λ _ → refl)
      (call⁺ (right s) (two-args⁺ (right (right s)) (var⁺ (left (right (right s))) here) (var⁺ (left (right (right (right s)))) here)) (+ᵗ (left (right s))))
      (λ i ())))
  (λ s i → below-right s) (λ s → sides (false ∷ []) [] s)

-- Recursions whose steps choose nothing: `twice`, `weigh`, and `isZero`, which is a
-- match without a recursive call, so that any place does for the next one.
twiceᵗ : TranslatesFor links twice
twiceᵗ s = rec⁺ s (λ s n _ → twiceᴸ s n) here (false ∷ false ∷ false ∷ []) (λ _ → nowhere)
  record { at-zero = λ _ _ → refl ; at-suc = λ _ _ _ → refl ; at-choice = λ _ _ _ _ _ → refl ; at-fail = λ _ _ → refl }
  zero⁺ (λ s → sucᵗ (λ _ → refl) (sucᵗ (λ _ → refl) (varᵗ here λ _ → refl))) (λ s i ()) (λ s i _ ())

weighᵗ : TranslatesFor links weigh
weighᵗ s = rec⁺ s (λ { s n ((_ , a) , _) → weighᴸ s a n }) here (false ∷ false ∷ false ∷ []) (λ _ → nowhere)
  record { at-zero = λ _ _ → refl ; at-suc = λ _ _ _ → refl ; at-choice = λ _ _ _ _ _ → refl ; at-fail = λ _ _ → refl }
  (λ s → suc⁺ s (var⁺ (left s) (there here)))
  (λ s → sucᵗ (λ _ → refl) (sucᵗ (λ _ → refl) (varᵗ here λ _ → refl))) (λ s i ()) (λ s i _ ())

isZeroᵗ : TranslatesFor links isZero
isZeroᵗ s = rec⁺ s (λ s n _ → isZeroᴸ s n) here (false ∷ []) (λ _ → nowhere)
  record { at-zero = λ _ _ → refl ; at-suc = λ _ _ _ → refl ; at-choice = λ _ _ _ _ _ → refl ; at-fail = λ _ _ → refl }
  (λ s → suc⁺ s (zero⁺ (left s))) (λ s → zeroᵗ λ _ → refl) (λ s i ()) (λ s i _ ())

------------------------------------------------------------------------
-- The controls of the review, each from the certificates above

private
  numᴱ : {Γ : Ctx} → Nat → Exp Γ nat
  numᴱ zero    = zeroᵉ
  numᴱ (suc n) = sucᵉ (numᴱ n)

  numᴸ : Nat → Natᴸ
  numᴸ zero    = zeroᴸ
  numᴸ (suc n) = sucᴸ (numᴸ n)

  number : {Γ : Ctx} (n : Nat) (s : Supply) → Tr Γ nat (numᴱ n) (λ _ → numᴸ n) (below s)
  number zero    s = zero⁺ s
  number (suc n) s = suc⁺ s (number n (left s))

  coin-called : {Γ : Ctx} (s : Supply) → Tr Γ nat (call coinᴱ ε) (λ _ → coinᴸ (left s)) (below s)
  coin-called s = call⁺ s (no-args⁺ (right s)) (coinᵗ (left s))

  upTo-next : (s : Supply) → Tr (∅ ▸ nat) nat (call upToᴱ (ε ▹ sucᵉ (var here))) (λ γ → upToᴸ (left s) (sucᴸ (snd γ))) (below s)
  upTo-next s = call⁺ s (one-arg⁺ (right s) (suc⁺ (left (right s)) (var⁺ (left (left (right s))) here))) (upToᵗ (left s))

upToTwoᵗ : TranslatesFor links upToTwo
upToTwoᵗ s = call⁺ s (one-arg⁺ (right s) (number 2 (left (right s)))) (upToᵗ (left s))

upToFailedᵗ : TranslatesFor links upToFailed
upToFailedᵗ s = call⁺ s (one-arg⁺ (right s) (suc⁺ (left (right s)) (fail⁺ (left (left (right s))) λ _ → refl))) (upToᵗ (left s))

sharedTwiceᵗ : TranslatesFor links sharedTwice
sharedTwiceᵗ s = call⁺ s (one-arg⁺ (right s) (number 2 (left (right s)))) (sharedᵗ (left s))

rankedᵗ : TranslatesFor links ranked
rankedᵗ s = bind⁺ s (coin-called (left s)) (pair⁺ (right s) (var⁺ (left (right s)) here) (upTo-next (left (right (right s)))))

rankedLastᵗ : TranslatesFor links rankedLast
rankedLastᵗ s = bind⁺ s (coin-called (left s)) (pair⁺ (right s) (upTo-next (left (right s))) (var⁺ (left (right (right s))) here))

-- The one-to-one correspondence of the closed programs follows by one theorem.
upToTwo-agrees : AgreesFor links upToTwo
upToTwo-agrees = closed-correct upToTwoᴸ (upToTwoᵗ [])
upToFailed-agrees : AgreesFor links upToFailed
upToFailed-agrees = closed-correct upToFailedᴸ (upToFailedᵗ [])
sharedTwice-agrees : AgreesFor links sharedTwice
sharedTwice-agrees = closed-correct sharedTwiceᴸ (sharedTwiceᵗ [])
ranked-agrees : AgreesFor links ranked
ranked-agrees = closed-correct rankedᴸ (rankedᵗ [])
rankedLast-agrees : AgreesFor links rankedLast
rankedLast-agrees = closed-correct rankedLastᴸ (rankedLastᵗ [])

------------------------------------------------------------------------
-- Answers written by hand, which none of the proofs above has used

_ : results upToTwoᴱ ≡ 2 ∷ 1 ∷ 0 ∷ []
_ = refl
_ : results upToFailedᴱ ≡ []
_ = refl
_ : results sharedTwiceᴱ ≡ 0 ∷ 4 ∷ []
_ = refl
_ : results rankedᴱ ≡ (0 , 1) ∷ (0 , 0) ∷ (1 , 2) ∷ (1 , 1) ∷ (1 , 0) ∷ []
_ = refl
_ : results rankedLastᴱ ≡ (1 , 0) ∷ (0 , 0) ∷ (2 , 1) ∷ (1 , 1) ∷ (0 , 1) ∷ []
_ = refl
