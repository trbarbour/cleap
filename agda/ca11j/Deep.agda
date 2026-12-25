{-# OPTIONS --cubical-compatible #-}

-- Step CA11J, the isolated driver of `CA11J.Deep.program`, and its only postulate: input
-- and output, one piece after the other. No proof is imported.
module Deep where

open import Agda.Builtin.IO
open import Agda.Builtin.List
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Unit
open import CA11J.Deep using (program)

{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
postulate interact : (String → List String) → IO ⊤
{-# COMPILE GHC interact = \ f -> T.getContents >>= \ s -> mapM_ T.putStr (f s) >> putStrLn "" #-}

main : IO ⊤
main = interact program
