{-# OPTIONS --cubical-compatible #-}

-- Step CA16A, the isolated driver, and its only postulate: input, and output piece by piece. A piece is evaluated and
-- printed before the next one is looked at, so the status is asked for after the checksum. No proof is imported.
module Main where

open import Agda.Builtin.IO
open import Agda.Builtin.List using (List)
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Unit
open import CA16A.Demands using (program)

{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
postulate in-turn : (String → List String) → IO ⊤
{-# COMPILE GHC in-turn = \ f -> T.getContents >>= mapM_ T.putStr . f >> T.putStr (Data.Text.pack "\n") #-}

main : IO ⊤
main = in-turn program
