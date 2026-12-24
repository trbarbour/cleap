{-# OPTIONS --safe --cubical-compatible #-}

-- A map out of the relabelled certificate has to keep the changed label. The step to more
-- fuel keeps the true one, so it isn't such a map, though both certificates are of one
-- outcome and one source under one translation.
-- expect: UnequalTerms
-- because: founded a m != founded relabelled m
module CA11D.WrongLabel where

open import Kics.Base
open import Kics.Runtime
open import Meaning.Demand using (Ty; Exp; ∅; Val)
open import CA10A.Answers
open import CA11D.Maps

module _ {τ : Ty} {e : Exp ∅ τ} {r s : Outcome (Val τ)} (a relabelled : Answers {τ} e r) (b : Answers {τ} e s) where

  true-label : a ⇒ b → a ⇒ b
  true-label f = keeping (move f) (keeps f)

  changed-label : a ⇒ b → relabelled ⇒ b
  changed-label f = keeping (move f) (keeps f)
