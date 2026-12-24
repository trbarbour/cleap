{-# OPTIONS --cubical-compatible #-}

-- Step CA10A, an isolated run (agda/ca10a/run.sh). The program is CA10A.Served, which is
-- checked with --safe; this file only adds input and output, its one postulate.
module Main where

open import Agda.Builtin.IO
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Unit
open import CA10A.Served using (program)

{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
postulate interact : (String → String) → IO ⊤
{-# COMPILE GHC interact = T.interact #-}

main : IO ⊤
main = interact program
