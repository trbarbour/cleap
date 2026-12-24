{-# OPTIONS --safe --erased-cubical --erasure #-}
-- The value that MainExplicit prints is proved to be false.
module ClaimExplicit where

open import Agda.Builtin.Bool
open import Agda.Builtin.Cubical.Path renaming (_≡_ to Path)
open import Explicit using (module Answer; answer)

@0 claim : Path (Answer.value answer) false
claim = Answer.is answer
