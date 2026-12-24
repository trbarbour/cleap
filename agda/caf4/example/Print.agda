{-# OPTIONS --erased-cubical --erasure #-}

-- Output, which is trusted: one postulate, bound to a Haskell function. No module with --safe imports this one.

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
