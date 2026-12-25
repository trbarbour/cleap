{-# OPTIONS --safe --cubical-compatible #-}

-- The evidence for each entry of the registry, and `Covered links` asks for a row
-- for every one of them. How each is covered is read off the constructor.
module Coverage where

open import Kics.Base
open import Kics.Examples hiding (one)
import Kics.Examples as X
open import Agreement using (ordered-pairs)
open import Link.Statement using (equal)
open import Link.Places using (TranslatesFor)
open import Link.Derive using (Certificates; derive)
open import Link.Evidence
open import Translated

-- The functions that the programs below call. Those with a recursion, and those that
-- they call, are in Translated.agda, written by hand.
written : Certificates
written = (quote +ᴱ , quote +ᵗ) ∷ (quote coinᴱ , quote coinᵗ) ∷ (quote doubleᴱ , quote doubleᵗ) ∷ (quote upToᴱ , quote upToᵗ)
  ∷ (quote sharedᴱ , quote sharedᵗ) ∷ (quote twiceᴱ , quote twiceᵗ) ∷ (quote weighᴱ , quote weighᵗ) ∷ (quote isZeroᴱ , quote isZeroᵗ) ∷ []

oneᵗ : TranslatesFor links X.one
oneᵗ = derive written links X.one
againᵗ : TranslatesFor links again
againᵗ = derive written links again
otherᵗ : TranslatesFor links other
otherᵗ = derive written links other
slotsᵗ : TranslatesFor links slots
slotsᵗ = derive written links slots

known : Certificates
known = (quote slotsᴱ , quote slotsᵗ) ∷ (quote oneᴱ , quote oneᵗ) ∷ (quote againᴱ , quote againᵗ) ∷ (quote otherᴱ , quote otherᵗ) ∷ written

coverage : Covered links
coverage =
    quote _+_ by translated +ᵗ
  , quote coin by both-ways coinᵗ (equal refl)
  , quote X.one by translated oneᵗ
  , quote upTo by translated upToᵗ
  , quote twice by translated twiceᵗ
  , quote double by translated doubleᵗ
  , quote sharedCoin by both-ways (derive known links sharedCoin) (equal refl)
  , quote freshCoins by both-ways (derive known links freshCoins) (equal refl)
  , quote sharedByCall by translated (derive known links sharedByCall)
  , quote ignoredCoin by both-ways (derive known links ignoredCoin) (equal refl)
  , quote ignoredFailure by both-ways (derive known links ignoredFailure) (equal refl)
  , quote sharedPair by both-ways (derive known links sharedPair) (equal refl)
  , quote doubleRec by both-ways (derive known links doubleRec) (equal refl)
  , quote contracted by translated (derive known links contracted)
  , quote upToThree by both-ways (derive known links upToThree) (equal refl)
  , quote differentBinders by translated (derive known links differentBinders)
  , quote failedSum by both-ways (derive known links failedSum) (equal refl)
  , quote unusedFailure by both-ways (derive known links unusedFailure) (equal refl)
  , quote freshPair by both-ways (derive known links freshPair) (equal refl)
  , quote twoWayPair by both-ways (derive known links twoWayPair) (equal refl)
  , quote shared by translated sharedᵗ
  , quote sharedOnce by both-ways (derive known links sharedOnce) (equal refl)
  , quote weigh by translated weighᵗ
  , quote weighed by both-ways (derive known links weighed) (equal refl)
  , quote letFresh by both-ways (derive known links letFresh) (equal refl)
  , quote boundFresh by translated (derive known links boundFresh)
  , quote orderedPair by both-ways (derive known links orderedPair) ordered-pairs
  , quote again by translated againᵗ
  , quote other by translated otherᵗ
  , quote againAlone by translated (derive known links againAlone)
  , quote otherAlone by translated (derive known links otherAlone)
  , quote withAgain by translated (derive known links withAgain)
  , quote withOther by translated (derive known links withOther)
  , quote withDouble by translated (derive known links withDouble)
  , quote twoOthers by translated (derive known links twoOthers)
  , quote isZero by translated isZeroᵗ
  , quote sucFailure by both-ways (derive known links sucFailure) (equal refl)
  , quote zeroTest by both-ways (derive known links zeroTest) (equal refl)
  , quote failedTest by both-ways (derive known links failedTest) (equal refl)
  , quote upToTwo by both-ways upToTwoᵗ (equal refl)
  , quote upToFailed by both-ways upToFailedᵗ (equal refl)
  , quote sharedTwice by both-ways sharedTwiceᵗ (equal refl)
  , quote ranked by both-ways rankedᵗ (equal refl)
  , quote rankedLast by translated rankedLastᵗ
  , quote slots by translated slotsᵗ
  , quote slotted by both-ways (derive known links slotted) (equal refl)
  , quote outerOfTwo by both-ways (derive known links outerOfTwo) (equal refl)
  , quote innerOfTwo by both-ways (derive known links innerOfTwo) (equal refl)
  , quote rebound by translated (derive known links rebound)
  , tt
