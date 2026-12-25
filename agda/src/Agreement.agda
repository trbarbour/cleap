{-# OPTIONS --safe --cubical-compatible #-}

-- The two sides next to each other. The source term, the program and the
-- observer come from the registry. The expected terms are those of
-- Meaning.Contract, written by hand, and the expected answers are written here.
-- These are examples. What is proved without computing is in Translated.agda.
module Agreement where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Examples
open import Link.Statement
open import Meaning.Demand using (Exp; ∅; _▸_; nat; Val; call; ε; _▹_; var; here; there; sucᵉ; pairᵉ; rec; bindᵉ; zeroᵉ)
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

-- Three arguments: the first is the outermost variable.
_ : slotsᴱ ≡ pairᵉ (var (there (there here))) (call C.plus (ε ▹ var (there here) ▹ call C.twice (ε ▹ var here)))
_ = refl
_ : slottedᴱ ≡ call slotsᴱ (ε ▹ call C.coin ε ▹ call C.coin ε ▹ call C.coin ε)
_ = refl

-- Two binders, and which of them is read. A fault in the helper that the generator and the
-- reader of source terms share would be made in both, so only this comparison finds it.
_ : outerOfTwoᴱ ≡ bindᵉ (call C.coin ε) (bindᵉ (call C.coin ε) (var (there here)))
_ = refl
_ : innerOfTwoᴱ ≡ bindᵉ (call C.coin ε) (bindᵉ (call C.coin ε) (var here))
_ = refl
_ : reboundᴱ ≡ bindᵉ (var (there here)) (bindᵉ (var (there here)) (pairᵉ (var here) (var (there here))))
_ = refl

------------------------------------------------------------------------
-- The finite checks, each of which computes both bags, are in Coverage.agda beside
-- the other evidence for each declaration. One of them needs this.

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

ordered-pairs : SameBag (results orderedPairᴱ) (pairs orderedPairᴸ)
ordered-pairs = exchange (0 , 0) (1 , 0) (0 , 1) ((1 , 1) ∷ [])

------------------------------------------------------------------------
-- Answers written by hand, for programs that the handwritten terms don't cover

-- Arguments of one type in their places: weigh 1 0 = 2 and weigh 1 3 = 8.
_ : results weighedᴱ ≡ 2 ∷ 8 ∷ []
_ = refl

-- Three slots: (a , b + 2c), with the last coin going first.
_ : results slottedᴱ ≡ (0 , 0) ∷ (0 , 2) ∷ (0 , 1) ∷ (0 , 3) ∷ (1 , 0) ∷ (1 , 2) ∷ (1 , 1) ∷ (1 , 3) ∷ []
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
