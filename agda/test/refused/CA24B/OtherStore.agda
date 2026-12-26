{-# OPTIONS --safe --cubical-compatible #-}

-- A check that began with one store goes on with the other. The store is in its type.
-- expect: UnequalTerms
-- because: list != compressed of type Keeping
module CA24B.OtherStore where

open import Kics.Base
open import CA11J.RoundsStores
open import CA12A.Controls using (deep)
open import CA24B.Checking

accepted : Verified compressed 1 deep 9
accepted = go-on 4 (begin compressed 1 deep 9)

refused : Verified compressed 1 deep 9
refused = go-on 4 (begin list 1 deep 9)
