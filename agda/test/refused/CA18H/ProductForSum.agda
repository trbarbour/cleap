{-# OPTIONS --safe --cubical-compatible #-}

-- `x or y` allows one bit above one parent and two above the other. Two bits for each of two parents is not the count.
-- expect: UnequalTerms
-- because: 3 != 4 of type Nat
module CA18H.ProductForSum where

open import Kics.Base
open import CA15C.Signature using (Counts; Domain)
open import CA15C.Booleans using (WithOr)
open import CA18H.Lists using (_*_)
open import CA18H.Controls

open Domain wide

accepted : Counts WithOr wide 2 (tell 2 (fresh 1 (start 1)) either) (1 + 2)
accepted = either-three

refused : Counts WithOr wide 2 (tell 2 (fresh 1 (start 1)) either) (2 * 2)
refused = either-three
