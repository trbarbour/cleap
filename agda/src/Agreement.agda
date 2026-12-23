{-# OPTIONS --safe --cubical-compatible #-}

-- The two sides next to each other. The source term, the program and the
-- observer come from the registry. The expected terms are those of
-- Meaning.Contract, written by hand, and the expected answers are written here.
-- These are examples. The theorem for all programs is the task of CA4.
module Agreement where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Examples
open import Link.Statement
open import Meaning.Demand using (Exp; ∅; _▸_; nat; Val; call; ε; _▹_; var; here; there; sucᵉ; rec; bindᵉ; zeroᵉ)
open import Meaning.Answers using (results)
open import Meaning.Unfold using (unfold)
open import Meaning.Contract using (#_)
import Meaning.Contract as C

numbers : (Supply → Natᴸ) → List Nat
numbers f = fst (runAll (observeNat (f [])))

pairs : (Supply → Pairᴸ) → List (Nat × Nat)
pairs f = fst (runAll (observePair (f [])))

------------------------------------------------------------------------
-- The terms read from the declarations are the handwritten ones, except that
-- they keep the call of `coin`, which has no arguments.

_ : unfold coinᴱ ≡ C.coin
_ = refl
_ : unfold sharedCoinᴱ ≡ C.sharedCoin
_ = refl
_ : unfold freshCoinsᴱ ≡ C.freshCoins
_ = refl
_ : unfold ignoredCoinᴱ ≡ C.ignoredCoin
_ = refl
_ : unfold ignoredFailureᴱ ≡ C.ignoredFailure
_ = refl
_ : unfold sharedPairᴱ ≡ C.sharedPair
_ = refl
_ : unfold unusedFailureᴱ ≡ C.unusedFailure
_ = refl
_ : unfold freshPairᴱ ≡ C.freshPair
_ = refl
_ : unfold twoWayPairᴱ ≡ C.twoWayPair
_ = refl

-- Definitions with arguments, and no difference at all.
_ : +ᴱ ≡ C.plus
_ = refl
_ : doubleᴱ ≡ C.double
_ = refl
_ : twiceᴱ ≡ C.twice
_ = refl
_ : upToᴱ ≡ C.upTo
_ = refl
_ : weighᴱ ≡ rec (var here) (sucᵉ (var (there here))) (sucᵉ (sucᵉ (var here)))
_ = refl

------------------------------------------------------------------------
-- The statement of CA4, for these programs, each by computing both bags. Reuse.agda
-- has the closed programs that are proved without that.

_ : AgreesFor links coin
_ = agrees-by coinᴱ coinᴸ observeNat (equal refl)
_ : AgreesFor links sharedCoin
_ = agrees-by sharedCoinᴱ sharedCoinᴸ observeNat (equal refl)
_ : AgreesFor links freshCoins
_ = agrees-by freshCoinsᴱ freshCoinsᴸ observeNat (equal refl)
_ : AgreesFor links ignoredCoin
_ = agrees-by ignoredCoinᴱ ignoredCoinᴸ observeNat (equal refl)
_ : AgreesFor links ignoredFailure
_ = agrees-by ignoredFailureᴱ ignoredFailureᴸ observeNat (equal refl)
_ : AgreesFor links sharedPair
_ = agrees-by sharedPairᴱ sharedPairᴸ observePair (equal refl)
_ : AgreesFor links unusedFailure
_ = agrees-by unusedFailureᴱ unusedFailureᴸ observeNat (equal refl)
_ : AgreesFor links freshPair
_ = agrees-by freshPairᴱ freshPairᴸ observePair (equal refl)
_ : AgreesFor links twoWayPair
_ = agrees-by twoWayPairᴱ twoWayPairᴸ observePair (equal refl)
_ : AgreesFor links failedSum
_ = agrees-by failedSumᴱ failedSumᴸ observeNat (equal refl)
_ : AgreesFor links sharedOnce
_ = agrees-by sharedOnceᴱ sharedOnceᴸ observeNat (equal refl)
_ : AgreesFor links weighed
_ = agrees-by weighedᴱ weighedᴸ observeNat (equal refl)

_ : AgreesFor links doubleRec
_ = agrees-by doubleRecᴱ doubleRecᴸ observeNat (equal refl)
_ : AgreesFor links upToThree
_ = agrees-by upToThreeᴱ upToThreeᴸ observeNat (equal refl)
_ : AgreesFor links letFresh
_ = agrees-by letFreshᴱ letFreshᴸ observeNat (equal refl)
_ : AgreesFor links sucFailure
_ = agrees-by sucFailureᴱ sucFailureᴸ observeNat (equal refl)
_ : AgreesFor links zeroTest
_ = agrees-by zeroTestᴱ zeroTestᴸ observeNat (equal refl)
_ : AgreesFor links failedTest
_ = agrees-by failedTestᴱ failedTestᴸ observeNat (equal refl)

-- The same bag in another order. An equation between the lists would be false.
source-order : results orderedPairᴱ ≡ (0 , 0) ∷ (1 , 0) ∷ (0 , 1) ∷ (1 , 1) ∷ []
source-order = refl
search-order : pairs orderedPairᴸ ≡ (0 , 0) ∷ (0 , 1) ∷ (1 , 0) ∷ (1 , 1) ∷ []
search-order = refl

exchange : {A : Set} (a b c : A) (l : List A) → SameBag (a ∷ b ∷ c ∷ l) (a ∷ c ∷ b ∷ l)
exchange {A} a b c l v = iso turn turn there-and-back there-and-back
  where
  turn : {x y z : A} → v ∈ (x ∷ y ∷ z ∷ l) → v ∈ (x ∷ z ∷ y ∷ l)
  turn (inl p)             = inl p
  turn (inr (inl p))       = inr (inr (inl p))
  turn (inr (inr (inl p))) = inr (inl p)
  turn (inr (inr (inr p))) = inr (inr (inr p))
  there-and-back : {x y z : A} (p : v ∈ (x ∷ y ∷ z ∷ l)) → turn (turn p) ≡ p
  there-and-back (inl p)             = refl
  there-and-back (inr (inl p))       = refl
  there-and-back (inr (inr (inl p))) = refl
  there-and-back (inr (inr (inr p))) = refl

_ : AgreesFor links orderedPair
_ = agrees-by orderedPairᴱ orderedPairᴸ observePair (exchange (0 , 0) (1 , 0) (0 , 1) ((1 , 1) ∷ []))

------------------------------------------------------------------------
-- Answers written by hand, for programs that the handwritten terms don't cover

-- Arguments of one type in their places: weigh 1 0 = 2 and weigh 1 3 = 8.
_ : results weighedᴱ ≡ 2 ∷ 8 ∷ []
_ = refl

-- The recursive result, shared.
_ : results sharedOnceᴱ ≡ 0 ∷ 2 ∷ []
_ = refl

-- `fresh` marks each occurrence that reflection sees, and a `let` has made two of
-- its one. Only `bind` shares.
_ : results letFreshᴱ ≡ 0 ∷ 1 ∷ 1 ∷ 2 ∷ []
_ = refl
_ : letFreshᴱ ≡ freshCoinsᴱ
_ = refl
_ : results boundFreshᴱ ≡ 0 ∷ 2 ∷ []
_ = refl
_ : boundFreshᴱ ≡ sharedCoinᴱ
_ = refl
