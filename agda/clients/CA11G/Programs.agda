{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11G, the source programs of the controls, and what the unchanged generator
-- makes of them. The registry extends the one of Kics.Examples, whose `coin`, `isZero`
-- and `shared` are used as they are.
module CA11G.Programs where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime
open import Kics.Examples hiding (one)
open import Link.Certify hiding (empty)
open import Link.Derive using (Certificates; derive)
open import Link.Translate
open import Link.Places
open import Meaning.Demand using (here; there)
open import Coverage using (known)

-- The two arms search differently. After zero there is a choice of its own, one side
-- of which reads `a`. After a successor `a` is all there is.
arms : Nat → Nat → Nat
arms a zero    = 1 ⁇ a
arms a (suc _) = a

-- One arm fails, and the other has an answer.
onlySuc : Nat → Nat
onlySuc zero    = failure
onlySuc (suc _) = 2

-- One arm uses `a`, and the other doesn't.
keep : Nat → Nat → Nat
keep a zero    = 0
keep a (suc _) = a

-- The arm goes on with what is behind the constructor.
before : Nat → Nat
before zero    = 0
before (suc n) = n

selfArms sharedOfCoin failingArm unselected unusedFailing halfUsed tailCoin beforeCoin : Nat
-- The bound coin is matched, and read again by the arm.
selfArms      = bind x ⇐ coin inn arms x x
-- An existing match on a computed number.
sharedOfCoin  = shared coin
failingArm    = onlySuc coin
unselected    = onlySuc (suc coin)
-- Failing binders: one that nothing uses, and one that only the arm not taken would use.
unusedFailing = bind y ⇐ failure inn (bind x ⇐ coin inn arms x x)
halfUsed      = bind y ⇐ failure inn keep y coin
-- What is behind the first constructor: ignored, and used by the arm.
tailCoin      = isZero (suc coin)
beforeCoin    = before (suc coin)

unquoteDecl armsᴸ armsᴱ R-arms = certify links (quote arms) armsᴸ armsᴱ R-arms
unquoteDecl onlySucᴸ onlySucᴱ R-onlySuc = certify R-arms (quote onlySuc) onlySucᴸ onlySucᴱ R-onlySuc
unquoteDecl keepᴸ keepᴱ R-keep = certify R-onlySuc (quote keep) keepᴸ keepᴱ R-keep
unquoteDecl beforeᴸ beforeᴱ R-before = certify R-keep (quote before) beforeᴸ beforeᴱ R-before
unquoteDecl selfArmsᴸ selfArmsᴱ R-selfArms = certify R-before (quote selfArms) selfArmsᴸ selfArmsᴱ R-selfArms
unquoteDecl sharedOfCoinᴸ sharedOfCoinᴱ R-sharedOfCoin = certify R-selfArms (quote sharedOfCoin) sharedOfCoinᴸ sharedOfCoinᴱ R-sharedOfCoin
unquoteDecl failingArmᴸ failingArmᴱ R-failingArm = certify R-sharedOfCoin (quote failingArm) failingArmᴸ failingArmᴱ R-failingArm
unquoteDecl unselectedᴸ unselectedᴱ R-unselected = certify R-failingArm (quote unselected) unselectedᴸ unselectedᴱ R-unselected
unquoteDecl unusedFailingᴸ unusedFailingᴱ R-unusedFailing = certify R-unselected (quote unusedFailing) unusedFailingᴸ unusedFailingᴱ R-unusedFailing
unquoteDecl halfUsedᴸ halfUsedᴱ R-halfUsed = certify R-unusedFailing (quote halfUsed) halfUsedᴸ halfUsedᴱ R-halfUsed
unquoteDecl tailCoinᴸ tailCoinᴱ R-tailCoin = certify R-halfUsed (quote tailCoin) tailCoinᴸ tailCoinᴱ R-tailCoin
unquoteDecl beforeCoinᴸ beforeCoinᴱ R-beforeCoin = certify R-tailCoin (quote beforeCoin) beforeCoinᴸ beforeCoinᴱ R-beforeCoin

registered : Registry
registered = R-beforeCoin

------------------------------------------------------------------------
-- The translations of the matches, by the rule for recursion. None of them calls
-- itself, so any place does for the next call. The unfoldings are the generated
-- equations, by `refl`.

armsᵗ : TranslatesFor registered arms
armsᵗ s = rec⁺ s (λ { s n ((_ , a) , _) → armsᴸ s a n }) here (false ∷ []) (λ _ → nowhere)
  record { at-zero = λ _ _ → refl ; at-suc = λ _ _ _ → refl ; at-choice = λ _ _ _ _ _ → refl ; at-fail = λ _ _ → refl }
  (λ s → choice⁺ s (suc⁺ (left s) (zero⁺ (left (left s)))) (var⁺ (right s) (there here)))
  (λ s → varᵗ (there (there (there here))) λ _ → refl) (λ s i ()) (λ s i _ ())

onlySucᵗ : TranslatesFor registered onlySuc
onlySucᵗ s = rec⁺ s (λ s n _ → onlySucᴸ s n) here (false ∷ []) (λ _ → nowhere)
  record { at-zero = λ _ _ → refl ; at-suc = λ _ _ _ → refl ; at-choice = λ _ _ _ _ _ → refl ; at-fail = λ _ _ → refl }
  (λ s → fail⁺ s λ _ → refl) (λ s → sucᵗ (λ _ → refl) (sucᵗ (λ _ → refl) (zeroᵗ λ _ → refl))) (λ s i ()) (λ s i _ ())

keepᵗ : TranslatesFor registered keep
keepᵗ s = rec⁺ s (λ { s n ((_ , a) , _) → keepᴸ s a n }) here (false ∷ []) (λ _ → nowhere)
  record { at-zero = λ _ _ → refl ; at-suc = λ _ _ _ → refl ; at-choice = λ _ _ _ _ _ → refl ; at-fail = λ _ _ → refl }
  zero⁺ (λ s → varᵗ (there (there (there here))) λ _ → refl) (λ s i ()) (λ s i _ ())

beforeᵗ : TranslatesFor registered before
beforeᵗ s = rec⁺ s (λ s n _ → beforeᴸ s n) here (false ∷ []) (λ _ → nowhere)
  record { at-zero = λ _ _ → refl ; at-suc = λ _ _ _ → refl ; at-choice = λ _ _ _ _ _ → refl ; at-fail = λ _ _ → refl }
  zero⁺ (λ s → varᵗ (there here) λ _ → refl) (λ s i ()) (λ s i _ ())

-- Those of the programs around them are put together by the library's macro.
certificates : Certificates
certificates = (quote armsᴱ , quote armsᵗ) ∷ (quote onlySucᴱ , quote onlySucᵗ) ∷ (quote keepᴱ , quote keepᵗ) ∷ (quote beforeᴱ , quote beforeᵗ) ∷ known

selfArmsᵗ : TranslatesFor registered selfArms
selfArmsᵗ = derive certificates registered selfArms
sharedOfCoinᵗ : TranslatesFor registered sharedOfCoin
sharedOfCoinᵗ = derive certificates registered sharedOfCoin
failingArmᵗ : TranslatesFor registered failingArm
failingArmᵗ = derive certificates registered failingArm
unselectedᵗ : TranslatesFor registered unselected
unselectedᵗ = derive certificates registered unselected
unusedFailingᵗ : TranslatesFor registered unusedFailing
unusedFailingᵗ = derive certificates registered unusedFailing
halfUsedᵗ : TranslatesFor registered halfUsed
halfUsedᵗ = derive certificates registered halfUsed
tailCoinᵗ : TranslatesFor registered tailCoin
tailCoinᵗ = derive certificates registered tailCoin
beforeCoinᵗ : TranslatesFor registered beforeCoin
beforeCoinᵗ = derive certificates registered beforeCoin
