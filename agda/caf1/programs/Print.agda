{-# OPTIONS --erased-cubical --erasure #-}
-- Input and output, trusted. It can't say --safe, and no probe imports it.
module Print where

open import Agda.Builtin.Bool
open import Agda.Builtin.IO public
open import Agda.Builtin.String
open import Agda.Builtin.Unit public

postulate putStrLn : String → IO ⊤
{-# FOREIGN GHC import qualified Data.Text.IO #-}
{-# COMPILE GHC putStrLn = Data.Text.IO.putStrLn #-}

print : Bool → IO ⊤
print true  = putStrLn "true"
print false = putStrLn "false"
