{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10A, a client: scores of finished answers in a commutative monoid. It asks
-- for certificates by `Answers` alone.
module CA10A.Scores where

open import Kics.Base
open import Kics.Runtime using (Outcome; answers; status; Exhausted)
open import Meaning.Demand using (Ty; Exp; ∅; Val)
open import CA9C.Observers using (Monoid; Commutative; fold; bag-score; from-positions; _∼[_]_)
open import CA10A.Answers

module _ {τ : Ty} {e : Exp ∅ τ} {r s : Outcome (Val τ)} (a : Answers {τ} e r) (b : Answers {τ} e s)
         (x : Exhausted (status r)) (y : Exhausted (status s)) where

  -- CA9C's relation on lists: one is a reordering of the other.
  reordered : answers r ∼[ false ] answers s
  reordered = from-positions _ _ (one-bag a b x y)

  one-score : {M : Set} (m : Monoid M) → Commutative m → (f : Val τ → M) → fold m f (answers r) ≡ fold m f (answers s)
  one-score m comm f = bag-score m f comm reordered
