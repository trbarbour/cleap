{-# OPTIONS --cubical-compatible #-}

-- Step CA22P, the isolated driver, and its only postulate: input and output. It prints what
-- `CA22P.Program.program` says of each line, one after the other. Putting all of it into
-- one text first would cost more than the small requests themselves.
module Main where

open import Agda.Builtin.IO
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Unit
open import CA22P.Program using (program)

{-# FOREIGN GHC import qualified Data.Text as T #-}
{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
postulate each-line : (String → String) → IO ⊤
{-# COMPILE GHC each-line = \ f -> T.getContents >>= mapM_ (T.putStr . f) . T.lines #-}

main : IO ⊤
main = each-line program
