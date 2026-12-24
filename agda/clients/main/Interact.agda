{-# OPTIONS --cubical-compatible #-}

-- Input and output of the compiled clients, and their only postulate: the program
-- is a function from what arrives at standard input to what is printed.
module Interact where

open import Agda.Builtin.IO public
open import Agda.Builtin.String public using (String)
open import Agda.Builtin.Unit public

{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
postulate interact : (String → String) → IO ⊤
{-# COMPILE GHC interact = T.interact #-}
