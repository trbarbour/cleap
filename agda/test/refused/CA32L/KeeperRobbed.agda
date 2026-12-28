{-# OPTIONS --safe --cubical-compatible #-}

-- Session 1 clears. If nobody asks who keeps the index, session 0 loses its three places, though it wasn't named.
-- expect: UnequalTerms
-- because: 0 != 3 of type Nat
module CA32L.KeeperRobbed where

open import Kics.Base
open import CA32L.Controls using (two-share ; after ; places-of-the-last ; keepers-ignored ; _then_)
open import CA32L.Thrift

accepted : places-of-the-last (after (two-share then together 1 [] [] ∷ []) (none-yet 2 9)) ≡ 3
accepted = refl

refused : places-of-the-last (keepers-ignored (after two-share (none-yet 2 9))) ≡ 3
refused = refl
