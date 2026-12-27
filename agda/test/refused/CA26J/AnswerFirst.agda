{-# OPTIONS --safe --cubical-compatible #-}

-- One subtree allows an answer and then the end, and not an answer and then more.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA26J.AnswerFirst where

open import Kics.Base
open import CA23C.Trace using (Trace; ended; silent; yields)
open import CA26J.Owed using (Allowed)

accepted : Allowed 1 (yields 7 ended)
accepted = tt

refused : Allowed 1 (yields 7 (silent ended))
refused = tt , tt
