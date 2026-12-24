{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10D. CA8's evidence for the search with a trie. Everything is carried along
-- the equality of outcomes. Nothing about positions is proved again.
module CA10D.Reader where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Meaning.Demand using (Val; _yields_)
open import Search.Certificate
open import Search.Programs
open import Search.Sources
open import Search.UpTo using (certified)
open import CA10D.Trie
open import CA10D.Agreement

module _ {A : Set} (n : Nat) (t : Tree A) where

  -- A position in the one list is a position in the other, with the same number.
  move : {v : A} → v ∈ answers (searchᵗ n t) → v ∈ answers (search n [] t)
  move {v} = subst (λ r → v ∈ answers r) (same-outcome n t)

  reader : {v : A} → v ∈ answers (searchᵗ n t) → Derivation [] t v
  reader m = sound n [] t (move m)

  reader-once : {v : A} (m m′ : v ∈ answers (searchᵗ n t)) → reader m ≡ reader m′ → m ≡ m′
  reader-once {v} m m′ e = back (same-outcome n t) m m′ (just-injective
    (trans (sym (find-sound n [] t (move m))) (trans (cong (find n [] t) e) (find-sound n [] t (move m′)))))
    where
    back : {r s : Outcome A} (p : r ≡ s) (m m′ : v ∈ answers r)
         → subst (λ r → v ∈ answers r) p m ≡ subst (λ r → v ∈ answers r) p m′ → m ≡ m′
    back refl m m′ e = e
    just-injective : {B : Set} {a b : B} → just a ≡ just b → a ≡ b
    just-injective {a = a} e = cong (λ { nothing → a ; (just x) → x }) e

-- For CA8's queries, with every number and every fuel: the whole certificate.
resultᵗ : (q : Query) → Nat → Outcome (Val (type q))
resultᵗ q fuel = searchᵗ fuel (tree q)

certifiedᵗ : (q : Query) (fuel : Nat) → Certificate {type q} (source-of q) (tree q) fuel (resultᵗ q fuel)
certifiedᵗ q fuel = subst (Certificate {type q} (source-of q) (tree q) fuel) (sym (same-outcome fuel (tree q))) (certified q fuel)

-- Used: the two zeros of `twoWayPair` have two source derivations, and an answer
-- before a cut has one.
two-zeros-apart : source (certifiedᵗ two-zeros 1) (inl refl) ≡ source (certifiedᵗ two-zeros 1) (inr (inl refl)) → ⊥
two-zeros-apart ()

before-the-cut : _yields_ {type (up-to 3)} (source-of (up-to 3)) 3
before-the-cut = source (certifiedᵗ (up-to 3) 1) (inl refl)
