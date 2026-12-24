{-# OPTIONS --safe --cubical-compatible #-}

-- The bridge to the definitions and theorems of CA4B (step CA9C, section 2): demands
-- on lifted values, the generated observer, the source meaning, and `any-order` and
-- `one-demand` proved again from the one comparison.
module CA9C.Bridge where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Types
open import Kics.Examples using (links; freshPair; freshPairᴸ; freshPairᴱ; sharedPair; sharedPairᴸ; sharedPairᴱ; coinᴸ)
open import Link.Follow
open import Link.Read
open import Link.Correct using (value-eq; Answer; Clear; open-correct; closed-correct)
open import Link.Statement using (Agrees; flip≅)
open import Link.Translate using (Region)
open import Link.Decided using (Within)
open import Link.Alike using (Kept)
open import Link.Places using (TranslatesFor)
open import Link.Derive using (derive)
open import Coverage using (known)
open import Meaning.Demand using (Ty; nat; _⊗_; Exp; ∅; Part; ⊥ᵖ; pairᵖ; wholeᴺ; _yields_)
open import Meaning.Demand using () renaming (joinᵖ to join-parts)
open import Meaning.Approximation
open import CA9C.Partial
open import CA9C.Pairs

numbers : {x y : Nat} → Prop (x ≡ y)
numbers = unique _≟_

------------------------------------------------------------------------
-- Two demands in sequence. To demand a part of a pair is an instance: by definition
-- `demandᴾ (pairᴸ a b) (pairᵖ p q)` is `demandᴺ a p >>=ᵀ λ _ → demandᴺ b q`.

module _ (σ τ : Ty) (t : Lifted σ) (u : Lifted τ) (p : Part σ) (q : Part τ) where

  joint-demands : Joint (demand σ t p) tt (demand τ u q) tt (demand σ t p >>=ᵀ λ _ → demand τ u q) tt
  joint-demands = joint
    (λ ω e → let a , b = holds (reads-two σ τ ω t u p q) e in reached (reads-demand σ ω t p) a , reached (reads-demand τ ω u q) b)
    (λ ω a b → reached (reads-two σ τ ω t u p q) (holds (reads-demand σ ω t p) a , holds (reads-demand τ ω u q) b))

  joint-demands′ : Joint (demand σ t p) tt (demand τ u q) tt (demand τ u q >>=ᵀ λ _ → demand σ t p) tt
  joint-demands′ = joint
    (λ ω e → let b , a = holds (reads-two τ σ ω u t q p) e in reached (reads-demand σ ω t p) a , reached (reads-demand τ ω u q) b)
    (λ ω a b → reached (reads-two τ σ ω u t q p) (holds (reads-demand τ ω u q) b , holds (reads-demand σ ω t p) a))

  -- CA4B's `any-order`, with the statement it has there.
  any-order-again : (δ : Decisions) → Corresponds δ (demand σ t p >>=ᵀ λ _ → demand τ u q) tt (demand τ u q >>=ᵀ λ _ → demand σ t p) tt
  any-order-again = joint-order tt-prop tt-prop tt-prop tt-prop joint-demands joint-demands′

-- A pair of lifted numbers, with any parts demanded, also nothing of one of them.
pair-demand : (a b : Natᴸ) (p q : Part nat) (δ : Decisions)
            → Derivation δ (demand (nat ⊗ nat) (pairᴸ a b) (pairᵖ p q)) tt ≅ Pairs δ (demand nat a p) tt (demand nat b q) tt
pair-demand a b p q = pairs≅ tt-prop tt-prop tt-prop (joint-demands nat nat a b p q)

-- One value, two parts of it. The two uses needn't ask for the same, and pairs that
-- fit are one demand for the joint part. CA4B's `one-demand` follows.
joint-parts : (τ : Ty) (t : Lifted τ) (p q r : Part τ) → AtMost τ p r → AtMost τ q r
            → Joint (demand τ t p) tt (demand τ t q) tt (demand τ t (join-parts τ p q)) tt
joint-parts τ t p q r x y = joint
  (λ ω e → let j = holds (reads-demand τ ω t _) e in
      reached (reads-demand τ ω t p) (atMost-trans τ _ _ _ (join-left τ p q r x y) j)
    , reached (reads-demand τ ω t q) (atMost-trans τ _ _ _ (join-right τ p q r x y) j))
  (λ ω a b → reached (reads-demand τ ω t _) (join-least τ p q _ (holds (reads-demand τ ω t p) a) (holds (reads-demand τ ω t q) b)))

shared-parts : (τ : Ty) (t : Lifted τ) (p q r : Part τ) → AtMost τ p r → AtMost τ q r → (δ : Decisions)
             → Derivation δ (demand τ t (join-parts τ p q)) tt ≅ Pairs δ (demand τ t p) tt (demand τ t q) tt
shared-parts τ t p q r x y = pairs≅ tt-prop tt-prop tt-prop (joint-parts τ t p q r x y)

one-demand-again : (τ : Ty) (t : Lifted τ) (p q r : Part τ) → AtMost τ p r → AtMost τ q r → (δ : Decisions)
                 → Corresponds δ (demand τ t p >>=ᵀ λ _ → demand τ t q) tt (demand τ t (join-parts τ p q)) tt
one-demand-again τ t p q r x y = joint-order tt-prop tt-prop tt-prop tt-prop (joint-demands τ τ t t p q) (joint-parts τ t p q r x y)

------------------------------------------------------------------------
-- The generated observer of pairs, and the source

observer-is-both : (a b : Natᴸ) → observePair (pairᴸ a b) ≡ both-of (observeNat a) (observeNat b)
observer-is-both a b = refl

observed : (a b : Natᴸ) (m n : Nat) (δ : Decisions)
         → Derivation δ (observePair (pairᴸ a b)) (m , n) ≅ Pairs δ (observeNat a) m (observeNat b) n
observed a b m n = pairs≅ numbers numbers (unique (value-eq (nat ⊗ nat))) (joint-both (observeNat a) (observeNat b) m n)

-- Source derivations of a pair are the compatible pairs of occurrences of the two
-- lifted components, whenever the program correspondence of CA4B holds.
source-pairs : (e : Exp ∅ (nat ⊗ nat)) (f : Supply → Pairᴸ) (a b : Natᴸ) → Agrees e f observePair → f [] ≡ pairᴸ a b
             → (m n : Nat) → _yields_ {nat ⊗ nat} e (m , n) ≅ Pairs [] (observeNat a) m (observeNat b) n
source-pairs e f a b agrees h m n = agrees (m , n) ∘≅ same h ∘≅ observed a b m n []
  where
  same : {x y : Pairᴸ} → x ≡ y → Derivation [] (observePair x) (m , n) ≅ Derivation [] (observePair y) (m , n)
  same refl = id≅

-- The coins of the two generated pairs, at the places where the generator put them.
one-coin next-coin : Natᴸ
one-coin  = coinᴸ (false ∷ false ∷ [])
next-coin = coinᴸ (false ∷ false ∷ true ∷ [])

freshPairᵗ : TranslatesFor links freshPair
freshPairᵗ = derive known links freshPair
sharedPairᵗ : TranslatesFor links sharedPair
sharedPairᵗ = derive known links sharedPair

fresh-source : (m n : Nat) → _yields_ {nat ⊗ nat} freshPairᴱ (m , n)
             ≅ Pairs [] (observeNat one-coin) m (observeNat next-coin) n
fresh-source = source-pairs freshPairᴱ freshPairᴸ _ _ (closed-correct freshPairᴸ (freshPairᵗ [])) refl

shared-source : (m n : Nat) → _yields_ {nat ⊗ nat} sharedPairᴱ (m , n)
              ≅ Pairs [] (observeNat one-coin) m (observeNat one-coin) n
shared-source = source-pairs sharedPairᴱ sharedPairᴸ _ _ (closed-correct sharedPairᴸ (sharedPairᵗ [])) refl

-- Demanding only the first component of the fresh pair, in the source and by pairs.
first-only : (m : Nat) → Answer freshPairᴱ [] tt (pairᵖ (wholeᴺ m) ⊥ᵖ)
           ≅ Pairs [] (demand nat one-coin (wholeᴺ m)) tt (demand nat next-coin ⊥ᵖ) tt
first-only m = flip≅ (open-correct (freshPairᵗ []) [] tt (λ i _ → refl) (λ i ()) (pairᵖ (wholeᴺ m) ⊥ᵖ) tt) ∘≅ pair-demand one-coin next-coin (wholeᴺ m) ⊥ᵖ []

------------------------------------------------------------------------
-- Two of the three private lemmas of Link.Correct, on adding the decisions of a
-- source derivation to the caller's state, are instances of the least union. The
-- premises are those that they have there. The third, `added-kept`, speaks of every
-- entry of a list, also of one that no lookup finds, and does need `OneWay`.

kept-into : (δ ω : Decisions) → Kept δ ω → Into δ ω
kept-into δ ω k i b e = k i b (entry i δ e)

added-least-again : (δ θ ω : Decisions) → Kept δ ω → Into θ ω → Into (merge δ θ) ω
added-least-again δ θ ω k = merge-below δ θ ω (kept-into δ ω k)

added-into-again : (A : Region) (δ θ : Decisions) → Within A δ → Clear A θ → Into θ (merge δ θ)
added-into-again A δ θ within clear = right-in (merge-least δ θ λ i b c d e →
  ⊥-elim (nothing≢just (trans (sym (clear i (within i b (entry i δ d)))) e)))
