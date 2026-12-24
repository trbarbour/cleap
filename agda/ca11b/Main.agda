{-# OPTIONS --cubical-compatible #-}

-- Step CA11B, the isolated driver that is timed, and its only postulate: input, and
-- output piece by piece. A piece is evaluated and printed before the next one is
-- looked at, so the order of a client's demands is the order of the list.
module Main where

open import Agda.Builtin.IO
open import Agda.Builtin.List using (List)
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Unit
open import CA11B.Demands using (program; unnamed)

{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
postulate in-turn : (String → List String) → IO ⊤
{-# COMPILE GHC in-turn = \ f -> T.getContents >>= mapM_ T.putStr . f >> T.putStr (Data.Text.pack "\n") #-}

main : IO ⊤
main = in-turn (program (λ _ b → b) unnamed)
