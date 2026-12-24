{-# OPTIONS --safe --cubical --guardedness #-}

-- Step CA8, the comparison with univalence, about the very certificates of
-- Search.Certificate. The correspondence of tree and source becomes a path from
-- the derivations in the tree (D) to those in the source (S). Along it the listing
-- of D by position is transported. `agreement` says what the result returns at each
-- position: the entry that the explicit maps select. A statement about the number
-- of entries alone would also hold of a permuted listing.
module Univalence.Enumeration where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence
open import Cubical.Data.Equality using (eqToPath)

open import Kics.Base using ([]; Nat)
import Kics.Bag as K
open import Kics.Runtime using (Tree; Derivation; Exhausted; Outcome; status; answers)
open import Link.Statement using (flip≅)
open import Meaning.Demand using (Ty; Exp; ∅; Val; _yields_)
open import Search.Certificate
open import Search.Positions
open import Univalence.Bridge using (asEquiv)

-- For any listing and any correspondence. The proof has two parts: `uaβ` for the
-- entry, and `transportRefl` for the number, on which transport does nothing.
transported-entry : {I A B : Type} (c : A K.≅ B) (f : I ≃ A) (i : I)
                  → equivFun (subst (I ≃_) (ua (asEquiv c)) f) i ≡ K.to c (equivFun f i)
transported-entry c f i = uaβ (asEquiv c) _ ∙ cong (λ i → K.to c (equivFun f i)) (transportRefl i)

module _ {τ : Ty} {e : Exp ∅ τ} {t : Tree (Val τ)} {n : Nat} {r : Outcome (Val τ)} (c : Certificate {τ} e t n r) where

  D≡S : (v : Val τ) → Derivation [] t v ≡ (_yields_ {τ} e v)
  D≡S v = ua (asEquiv (flip≅ (translation c v)))

  module _ (x : Exhausted (status r)) (v : Val τ) where
    transported : Fin (copies c v) ≃ (_yields_ {τ} e v)
    transported = subst (Fin (copies c v) ≃_) (D≡S v) (asEquiv (enumerateD c x v))

    agreement : (j : Fin (copies c v)) → equivFun transported j ≡ K.to (enumerateS c x v) j
    agreement = transported-entry (flip≅ (translation c v)) (asEquiv (enumerateD c x v))

    -- So the explicit inverse finds the number of a transported entry again.
    recovers : (j : Fin (copies c v)) → K.from (enumerateS c x v) (equivFun transported j) ≡ j
    recovers j = cong (K.from (enumerateS c x v)) (agreement j) ∙ eqToPath (K.from-to (enumerateS c x v) j)

    -- And it is the source derivation behind that position of the returned list.
    behind : (j : Fin (copies c v)) → equivFun transported j ≡ source c (position c v j)
    behind j = agreement j ∙ eqToPath (by-position c x v j)
