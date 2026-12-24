{-# OPTIONS --safe --erased-cubical --erasure --guardedness #-}

-- The agreement of a search with another fuel, for this search.
-- expect: UnequalTerms
-- because: fuel != (suc fuel) of type
module AgreementOfAnother where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Equality using (eqToPath)
import Kics.Bag as K
open import Kics.Base using (Nat; suc)
open import Kics.Runtime using (Outcome)
open import Meaning.Demand using (Val)
open import Search.Certificate using (enumerateS; source)
open import Search.Programs using (Query; type)
open import Univalence.Searched
open import SearchWithEvidence using (Answer; answer)

operation : (q : Query) (fuel : Nat) → Outcome (Val (type q))
operation q fuel = found (run q fuel)

accepted : (q : Query) (fuel : Nat) → Answer q fuel
accepted q fuel = answer (found r) (certificate r) (source (certificate r))
  λ x v j → cong (K.from (enumerateS (certificate r) x v)) (agrees r x v j) ∙ eqToPath (K.from-to (enumerateS (certificate r) x v) j)
  where r = run q fuel

refused : (q : Query) (fuel : Nat) → Answer q fuel
refused q fuel = answer (found r) (certificate r) (source (certificate r))
  λ x v j → cong (K.from (enumerateS (certificate r) x v)) (agrees (run q (suc fuel)) x v j) ∙ eqToPath (K.from-to (enumerateS (certificate r) x v) j)
  where r = run q fuel
