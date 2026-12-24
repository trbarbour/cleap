{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11A, the client with the source's own evaluator: its list, and that list reversed.
-- No generated program and no search is used. The request is a pair of numbers to ask about.
module CA11A.Source where

open import Kics.Base
open import CA10A.Consumer
open import CA10A.FromSource using (reference; backwards)
open import CA11A.Empty using (twice)
open import CA11A.Report
open import Agda.Builtin.String using (String)

program : String → String
program = answering λ { (a ∷ b ∷ []) → just (report (provided _ (reference twice)) (provided _ (backwards twice)) (a , b)) ; _ → nothing }
