{-# OPTIONS --safe --cubical-compatible #-}

-- A side that is dropped must get its own paths back. With all paths, number 2 gets the path of the other side. For number 1, on that other side, nothing changes.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA28Q.AllPathsBack where

open import Kics.Base
open import CA24L.Controls using (xy)
open import CA25F.Select using (selected)
open import CA27G.Controls using (second-late)
open import CA28Q.Bounded
open import CA28Q.Controls using (careless ; late)

accepted : fst (request (careless (snd (request late 0))) 1) ≡ selected 2 xy 2 [] second-late 1
accepted = refl

refused : fst (request (careless (snd (request late 0))) 2) ≡ selected 2 xy 2 [] second-late 2
refused = refl
