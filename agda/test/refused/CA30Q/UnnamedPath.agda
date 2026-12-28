{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30Q: the path that always goes on is claimed to be a witness, where another one has to be named.
-- expect: UnequalTerms
-- because: false != true
module CA30Q.UnnamedPath where

open import Kics.Base
open import CA30Q.Controls using (named; unnamed; witness)

accepted : witness named ≡ true
accepted = refl

refused : witness unnamed ≡ true
refused = refl
