{-# OPTIONS --cubical-compatible #-}

-- Step CA34I, the connector problem as a program: Saved.Driver with its client. Its only postulate is
-- input and output. No proof is imported.
module Connector where

open import Agda.Builtin.IO
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Unit
open import Saved.Driver using (every-line; short-form)
open import CA34I.Connector using (fill-client)

{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
postulate interact : (String → String) → IO ⊤
{-# COMPILE GHC interact = T.interact #-}

main : IO ⊤
main = interact (every-line (short-form 90) fill-client)
