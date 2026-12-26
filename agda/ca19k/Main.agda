{-# OPTIONS --cubical-compatible #-}

-- Step CA19K, the driver that prints: the texts of `CA19K.Program.serve` for each line of
-- its input. Its only postulate is input and output. No proof is imported.
module Main where

open import Agda.Builtin.IO
open import Agda.Builtin.List
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Unit
open import CA19K.Program using (serve)

{-# FOREIGN GHC import qualified Data.Text as T #-}
{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
postulate each-line : (String → List String) → IO ⊤
{-# COMPILE GHC each-line = \ f -> T.getContents >>= mapM_ (mapM_ T.putStr . f) . T.lines #-}

main : IO ⊤
main = each-line serve
