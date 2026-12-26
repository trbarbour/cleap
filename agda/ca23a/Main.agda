{-# OPTIONS --cubical-compatible #-}

-- Step CA23A, the isolated driver, and its only postulate: input and output. It reads one
-- line and prints the pages of `CA23A.Program.serve-line`, each before the next one is
-- asked for. No proof is imported.
module Main where

open import Agda.Builtin.IO
open import Agda.Builtin.List
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Unit
open import CA23A.Program using (serve-line)

{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
postulate each : (String → List String) → IO ⊤
{-# COMPILE GHC each = \ f -> T.getLine >>= mapM_ T.putStr . f #-}

main : IO ⊤
main = each serve-line
