{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11A, the least that can be linked: the client with the provider that always stops
-- at once, on both sides. The request is a pair of numbers to ask about.
module CA11A.Bare where

open import Kics.Base
open import CA11A.Empty
open import CA11A.Report
open import Agda.Builtin.String using (String)

program : String → String
program = answering λ { (a ∷ b ∷ []) → just (report (nothing-yet twice) (nothing-yet twice) (a , b)) ; _ → nothing }
