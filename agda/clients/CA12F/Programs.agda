{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12F, part 3. Declarations of three and of four arguments without a recursion of
-- their own, their callers, and what the unchanged generator makes of them. The registry
-- extends the one of Kics.Examples.
module CA12F.Programs where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime
open import Kics.Examples hiding (one)
open import Link.Certify hiding (empty)
open import Link.Derive using (Certificates)
open import Link.Places using (TranslatesFor)
open import Coverage using (known)
open import CA12F.Derive

-- Every slot counts differently, and nothing looks at the last.
three : Nat → Nat → Nat → Pair
three a b c = pair (suc a) (b + (b + a))

-- Four arguments of two types, all told apart. The pair in the third slot is ignored, and
-- the function has a choice of its own.
four : Nat → Nat → Pair → Nat → Pair
four a b p d = pair (suc a ⁇ b) (suc (suc (d + a)))

-- Open callers, whose arguments are variables in another order, and calls inside calls.
turned : Nat → Nat → Nat → Pair
turned a b c = three b c a
nested : Nat → Nat → Nat → Pair
nested a b c = four c (b + a) (three c b a) (suc b)

values unusedFailure₃ sharedThree freshThree unusedFailure₄ sharedFour freshFour lateFour nestedCoins : Pair
values         = three 1 2 0
unusedFailure₃ = three 1 2 failure
-- One coin in two slots, through a variable; and a coin for each slot.
sharedThree    = bind x ⇐ coin inn three x x failure
freshThree     = three coin (fresh coin) failure
unusedFailure₄ = four 1 4 (pair failure failure) 3
sharedFour     = bind x ⇐ coin inn four x 4 (pair x failure) x
freshFour      = four coin 4 (pair failure failure) (fresh coin)
-- The two coins are both beyond the first slot.
lateFour       = four 1 coin (pair failure failure) (fresh coin)
nestedCoins    = bind x ⇐ coin inn nested x (fresh coin) x

unquoteDecl threeᴸ threeᴱ R-three = certify links (quote three) threeᴸ threeᴱ R-three
unquoteDecl fourᴸ fourᴱ R-four = certify R-three (quote four) fourᴸ fourᴱ R-four
unquoteDecl turnedᴸ turnedᴱ R-turned = certify R-four (quote turned) turnedᴸ turnedᴱ R-turned
unquoteDecl nestedᴸ nestedᴱ R-nested = certify R-turned (quote nested) nestedᴸ nestedᴱ R-nested
unquoteDecl valuesᴸ valuesᴱ R-values = certify R-nested (quote values) valuesᴸ valuesᴱ R-values
unquoteDecl unusedFailure₃ᴸ unusedFailure₃ᴱ R-unusedFailure₃ = certify R-values (quote unusedFailure₃) unusedFailure₃ᴸ unusedFailure₃ᴱ R-unusedFailure₃
unquoteDecl sharedThreeᴸ sharedThreeᴱ R-sharedThree = certify R-unusedFailure₃ (quote sharedThree) sharedThreeᴸ sharedThreeᴱ R-sharedThree
unquoteDecl freshThreeᴸ freshThreeᴱ R-freshThree = certify R-sharedThree (quote freshThree) freshThreeᴸ freshThreeᴱ R-freshThree
unquoteDecl unusedFailure₄ᴸ unusedFailure₄ᴱ R-unusedFailure₄ = certify R-freshThree (quote unusedFailure₄) unusedFailure₄ᴸ unusedFailure₄ᴱ R-unusedFailure₄
unquoteDecl sharedFourᴸ sharedFourᴱ R-sharedFour = certify R-unusedFailure₄ (quote sharedFour) sharedFourᴸ sharedFourᴱ R-sharedFour
unquoteDecl freshFourᴸ freshFourᴱ R-freshFour = certify R-sharedFour (quote freshFour) freshFourᴸ freshFourᴱ R-freshFour
unquoteDecl lateFourᴸ lateFourᴱ R-lateFour = certify R-freshFour (quote lateFour) lateFourᴸ lateFourᴱ R-lateFour
unquoteDecl nestedCoinsᴸ nestedCoinsᴱ R-nestedCoins = certify R-lateFour (quote nestedCoins) nestedCoinsᴸ nestedCoinsᴱ R-nestedCoins

registered : Registry
registered = R-nestedCoins

------------------------------------------------------------------------
-- Their translations: for all arguments, all callers and all partial demands

threeᵗ : TranslatesFor registered three
threeᵗ = derive-any known registered three
fourᵗ : TranslatesFor registered four
fourᵗ = derive-any known registered four

certificates : Certificates
certificates = (quote threeᴱ , quote threeᵗ) ∷ (quote fourᴱ , quote fourᵗ) ∷ known

turnedᵗ : TranslatesFor registered turned
turnedᵗ = derive-any certificates registered turned
nestedᵗ : TranslatesFor registered nested
nestedᵗ = derive-any certificates registered nested

all-certificates : Certificates
all-certificates = (quote turnedᴱ , quote turnedᵗ) ∷ (quote nestedᴱ , quote nestedᵗ) ∷ certificates

valuesᵗ : TranslatesFor registered values
valuesᵗ = derive-any certificates registered values
unusedFailure₃ᵗ : TranslatesFor registered unusedFailure₃
unusedFailure₃ᵗ = derive-any certificates registered unusedFailure₃
sharedThreeᵗ : TranslatesFor registered sharedThree
sharedThreeᵗ = derive-any certificates registered sharedThree
freshThreeᵗ : TranslatesFor registered freshThree
freshThreeᵗ = derive-any certificates registered freshThree
unusedFailure₄ᵗ : TranslatesFor registered unusedFailure₄
unusedFailure₄ᵗ = derive-any certificates registered unusedFailure₄
sharedFourᵗ : TranslatesFor registered sharedFour
sharedFourᵗ = derive-any certificates registered sharedFour
freshFourᵗ : TranslatesFor registered freshFour
freshFourᵗ = derive-any certificates registered freshFour
lateFourᵗ : TranslatesFor registered lateFour
lateFourᵗ = derive-any certificates registered lateFour
nestedCoinsᵗ : TranslatesFor registered nestedCoins
nestedCoinsᵗ = derive-any all-certificates registered nestedCoins
