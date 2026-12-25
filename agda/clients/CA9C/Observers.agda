{-# OPTIONS --safe --cubical-compatible #-}

-- What an observer of a finished search can forget (step CA9C, section 4). What
-- concerns lists alone is in CA9C.Lists, which this module hands on.
module CA9C.Observers where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Link.Follow
open import Meaning.Approximation using (Prop)
open import Meaning.Demand using (Ty; Exp; ∅; Val)
open import Meaning.Answers using (results; results≅)
open import CA9C.Lists public
open import CA9C.Pairs

private
  turned : {A B : Set} → A ≅ B → B ≅ A
  turned f = iso (from f) (to f) (to-from f) (from-to f)

------------------------------------------------------------------------
-- Finished searches. Their answers are exact, so corresponding derivations give the
-- same bag, and no commutative score can tell the two apart.

all-answers : {A : Set} → Tree A → List A
all-answers t = fst (runAll t)

same-bag : {A : Set} (t u : Tree A) → ((v : A) → Derivation [] t v ≅ Derivation [] u v) → all-answers t ∼[ false ] all-answers u
same-bag t u f = from-positions _ _ λ v → snd (runAll t) ∘≅ f v ∘≅ turned (snd (runAll u))

-- A pair computed in either order, for any two trees, also when they share choices.
order-forgotten : {A B M : Set} → ({x y : A} → Prop (x ≡ y)) → ({x y : B} → Prop (x ≡ y)) → (t : Tree A) (u : Tree B)
                → (m : Monoid M) → Commutative m → (f : A × B → M)
                → fold m f (all-answers (both-of t u)) ≡ fold m f (all-answers (both-of′ t u))
order-forgotten uᴬ uᴮ t u m comm f = bag-score m f comm (same-bag (both-of t u) (both-of′ t u) λ { (v , w) →
  fst (joint-order uᴬ uᴮ (pair-prop uᴬ uᴮ) (pair-prop uᴬ uᴮ) (joint-both t u v w) (joint-both′ t u v w) []) })

-- And the answers of the source, for a program with CA4B's correspondence.
source-score : {τ : Ty} {M : Set} (e : Exp ∅ τ) (t : Tree (Val τ)) → ((v : Val τ) → Meaning.Demand._yields_ e v ≅ Derivation [] t v)
             → (m : Monoid M) → Commutative m → (f : Val τ → M) → fold m f (results e) ≡ fold m f (all-answers t)
source-score e t agrees m comm f = bag-score m f comm (from-positions _ _ λ v → results≅ e v ∘≅ agrees v ∘≅ turned (snd (runAll t)))
