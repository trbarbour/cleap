{-# OPTIONS --cubical-compatible #-}

-- Step CA38O, the isolated driver, and its only postulate: input and output. Two lines are one request: the limits, and
-- the line for CA37O's client. It prints what `CA38O.Program.program` says of them, one request after the other. It reads
-- all of its input first, and nothing here limits that.
module Main where

open import Agda.Builtin.IO
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Unit
open import CA38O.Program using (program)

{-# FOREIGN GHC import qualified Data.Text as T #-}
{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
{-# FOREIGN GHC
inPairs :: (T.Text -> T.Text -> T.Text) -> [T.Text] -> IO ()
inPairs f (a : b : rest) = T.putStr (f a b) >> inPairs f rest
inPairs _ [_]            = putStrLn "no second line"
inPairs _ []             = return ()
  #-}
postulate each-pair : (String → String → String) → IO ⊤
{-# COMPILE GHC each-pair = \ f -> T.getContents >>= inPairs f . T.lines #-}

main : IO ⊤
main = each-pair program
