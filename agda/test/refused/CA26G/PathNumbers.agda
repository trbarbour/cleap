{-# OPTIONS --safe --cubical-compatible #-}

-- The updates come in the order of the paths, but their numbers are those of the request. The tree draws y, the second key of the request, so the second update is row 2 and not row 1. If the request has y first, both numberings are the same.
-- expect: UnequalTerms
-- because: 1 != 2 of type Nat
module CA26G.PathNumbers where

open import Kics.Base
open import CA14C.Program using (map)
open import CA20C.Controls using (x ; y)
open import CA24L.Controls using (xy)
open import CA26G.Controls

accepted : path-numbers 2 (y , x , tt) 0 1 [] second-draw ≡ map fst (settle 2 (y , x , tt) 0 1 [] second-draw)
accepted = refl

refused : path-numbers 2 xy 0 1 [] second-draw ≡ map fst (settle 2 xy 0 1 [] second-draw)
refused = refl
