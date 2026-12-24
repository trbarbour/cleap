{-# OPTIONS --cubical-compatible #-}

-- Step CA10J, the second driver: the client that looks at labels, compiled with its evidence.
-- `CA10J.Places.program` is a function from a request to what is printed.
module MainPlaces where

open import Agda.Builtin.IO
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Unit
open import CA10J.Places using (program)

{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
postulate interact : (String → String) → IO ⊤
{-# COMPILE GHC interact = T.interact #-}

main : IO ⊤
main = interact program
