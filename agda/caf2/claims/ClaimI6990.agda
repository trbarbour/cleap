{-# OPTIONS --safe --erased-cubical --erasure #-}
-- The value that MainI6990 prints is proved to be false.
module ClaimI6990 where

open import Agda.Builtin.Bool
open import Agda.Builtin.Cubical.Path renaming (_≡_ to Path)
open import I6990Proof

@0 claim : Path (Answer.value answer) false
claim = Answer.is answer
