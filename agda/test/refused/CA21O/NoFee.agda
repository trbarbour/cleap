{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21O: the query's translation offered for the program without the fee. The two have
-- the same type and differ in one unit of the guard.
-- expect: UnequalTerms
-- because: Kics.Types.Natᴸ.sucᴸ
module CA21O.NoFee where

open import Kics.Base
open import Meaning.Demand using (nat; _⊗_)
open import Search.Certificate using (Translation)
open import CA18B.Fee using (tree-of)
open import CA21O.Source using (source-of; translation-of)
open import CA21O.Controls using (feeless-tree)

accepted : (t b c : Nat) → Translation {nat ⊗ nat} (source-of t b c) (tree-of t b c)
accepted = translation-of

wrong : (t b c : Nat) → Translation {nat ⊗ nat} (source-of t b c) (feeless-tree t b c)
wrong = translation-of
