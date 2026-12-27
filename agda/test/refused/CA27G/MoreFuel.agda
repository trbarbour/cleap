{-# OPTIONS --safe --cubical-compatible #-}

-- With one unit two rows win, with two units four do. The index of the first search doesn't have the third. Both have number 1.
-- expect: UnequalTerms
-- because: nothing !=
module CA27G.MoreFuel where

open import Kics.Base
open import CA24L.Controls using (xy)
open import CA25F.Select using (selected)
open import CA27G.Controls using (stale ; second-late)

accepted : stale 1 ≡ selected 2 xy 2 [] second-late 1
accepted = refl

refused : stale 2 ≡ selected 2 xy 2 [] second-late 2
refused = refl
