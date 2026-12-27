{-# OPTIONS --safe --cubical-compatible #-}

-- The same plan with another decision. Both stand at 0 to 4.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA30J.OtherDecisions where

open import Kics.Base
open import CA30J.Controls
open import CA30J.Tied

accepted : Saved (wants-y false)
accepted = more 1 (begin (wants-y false) 0)

refused : Saved (wants-y true)
refused = more 1 (begin (wants-y false) 0)
