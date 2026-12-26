{-# OPTIONS --safe --cubical-compatible #-}

-- Two successes with the same answer and the same fuel have decided `b` differently, and the key doesn't say so.
-- expect: UnequalTerms
-- because: 4 != 2 of type Nat
module CA24N.AnswerAndFuel where

open import Kics.Base
open import Kics.Runtime
open import CA20L.Product using (pair)
open import CA24N.Reuse
open import CA24N.Controls

accepted : size (answers (fst (stored (its-keys five-six) same-fuel 3 twice-zero five-six))) ≡ size (answers (search 3 [] (pair twice-zero five-six)))
accepted = refl

refused : size (answers (fst (stored nothing-noted same-fuel 3 twice-zero five-six))) ≡ size (answers (search 3 [] (pair twice-zero five-six)))
refused = refl
