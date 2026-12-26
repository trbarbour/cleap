{-# OPTIONS --cubical-compatible #-}

-- Step CA21M, the isolated driver, and its only postulate: input and output. It prints what
-- `CA21M.Program.program` says of each line, one after the other. Putting all of it into
-- one text first would cost more than the small requests themselves.
module Main where

open import Agda.Builtin.IO
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Unit
open import CA21M.Program using (program)

{-# FOREIGN GHC import qualified Data.Text as T #-}
{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
postulate each-line : (String → String) → IO ⊤
{-# COMPILE GHC each-line = \ f -> T.getContents >>= mapM_ (T.putStr . f) . T.lines #-}

main : IO ⊤
main = each-line program
