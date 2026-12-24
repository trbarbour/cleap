{-# OPTIONS --cubical-compatible #-}

-- The program that agda/ca10c/measure.py times. Its input and output are the one
-- postulate; what it computes is CA10C.Modes.answer.
module Main where

open import Agda.Builtin.IO
open import Agda.Builtin.String
open import Agda.Builtin.Unit
open import CA10C.Modes using (answer)

{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
postulate interact : (String → String) → IO ⊤
{-# COMPILE GHC interact = T.interact #-}

main : IO ⊤
main = interact answer
