{-# OPTIONS --cubical-compatible #-}

-- Step CA34I, the coins as a program written by hand, the reference for saved/Main. Its only
-- postulate is input and output. No proof is imported.
module Main where

open import Agda.Builtin.IO
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Unit
open import CA34I.Before using (program)

{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
postulate interact : (String → String) → IO ⊤
{-# COMPILE GHC interact = T.interact #-}

main : IO ⊤
main = interact program
