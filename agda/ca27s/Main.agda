{-# OPTIONS --cubical-compatible #-}

-- Step CA27S, the isolated driver, and its only postulate: input and output. It prints the
-- pieces that `CA27S.Program.program` gives for each line, one after the other.
module Main where

open import Agda.Builtin.IO
open import Agda.Builtin.List using (List)
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Unit
open import CA27S.Program using (program)

{-# FOREIGN GHC import qualified Data.Text as T #-}
{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
postulate each-line : (String → List String) → IO ⊤
{-# COMPILE GHC each-line = \ f -> T.getContents >>= mapM_ (mapM_ T.putStr . f) . T.lines #-}

main : IO ⊤
main = each-line program
