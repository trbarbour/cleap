{-# OPTIONS --safe --cubical-compatible #-}

-- A client that holds Answers can't ask by which tree and fuel they were found.
-- expect: UnequalTerms
-- because: (Answers e r) !=< (Certificate
module CA10A.AskedForRun where

open import Kics.Base
open import Kics.Runtime using (Tree; Outcome; search)
open import Meaning.Demand using (Ty; Exp; ∅; Val)
open import Search.Certificate using (Certificate; this-run)
open import CA10A.Answers

module _ {τ : Ty} {e : Exp ∅ τ} {t : Tree (Val τ)} {n : Nat} {r : Outcome (Val τ)} where

  accepted : Certificate {τ} e t n r → r ≡ search n [] t
  accepted c = this-run c

  refused : Answers {τ} e r → r ≡ search n [] t
  refused a = this-run a
