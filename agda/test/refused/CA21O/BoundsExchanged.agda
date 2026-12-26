{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21O: a certificate for the query with its two bounds exchanged.
-- expect: UnequalTerms
-- because: c != b
module CA21O.BoundsExchanged where

open import Kics.Base
open import Meaning.Demand using (nat; _⊗_)
open import Search.Certificate using (Certificate)
open import CA18B.Fee using (tree-of)
open import CA21O.Source using (source-of; result; certified)

accepted : (t b c m : Nat) → Certificate {nat ⊗ nat} (source-of t b c) (tree-of t b c) m (result t b c m)
accepted = certified

wrong : (t b c m : Nat) → Certificate {nat ⊗ nat} (source-of t b c) (tree-of t c b) m (result t c b m)
wrong t b c = certified t c b
