{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10A, the adapter for CA8's search. Its certificate already has the premises
-- of `introduce`. The tree and the fuel stay in this module.
module CA10A.FromSearch where

open import Kics.Base
open import Kics.Runtime using (Tree; Outcome)
open import Meaning.Demand using (Ty; Exp; ∅; Val)
open import Search.Certificate
open import Search.Programs using (Query; type; tree; result)
open import Search.Sources using (source-of)
open import Search.UpTo using (certified)
open import CA10A.Answers
open import CA10A.Provider

module _ {τ : Ty} {e : Exp ∅ τ} {t : Tree (Val τ)} {n : Nat} {r : Outcome (Val τ)} (c : Certificate {τ} e t n r) where

  from-certificate : Answers {τ} e r
  from-certificate = introduce (translation c) (soundness c) (distinct c) (exactness c) (same-map c)

  -- CA8 meets the separate law: positions are read as its own `soundness` reads them.
  certificate-follows : Follows from-certificate (translation c) (soundness c)
  certificate-follows = introduce-follows (translation c) (soundness c) (distinct c) (exactness c) (same-map c)

searched : (q : Query) (fuel : Nat) → Answers {type q} (source-of q) (result q fuel)
searched q fuel = from-certificate (certified q fuel)
