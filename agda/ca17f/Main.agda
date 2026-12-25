{-# OPTIONS --cubical-compatible #-}

-- Step CA17F, the isolated driver. It has two postulates: input and output, and a bell that
-- counts how many nodes of the tree are forced. The count goes to the error stream. What
-- it runs is `CA17F.Program.program`. No proof is imported.
module Main where

open import Agda.Builtin.IO
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Unit
open import CA17F.Program using (program)

{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
{-# FOREIGN GHC import qualified Data.IORef as R #-}
{-# FOREIGN GHC import qualified System.IO as S #-}
{-# FOREIGN GHC import qualified System.IO.Unsafe as U #-}
{-# FOREIGN GHC
nodes :: R.IORef Integer
nodes = U.unsafePerformIO (R.newIORef 0)
{-# NOINLINE nodes #-}

ring :: a -> a
ring t = U.unsafePerformIO (R.modifyIORef' nodes (+ 1) >> return t)
{-# NOINLINE ring #-}
  #-}

postulate
  interact : (String → String) → IO ⊤
  bell     : {T : Set} → T → T

{-# COMPILE GHC interact = \ f -> T.interact f >> R.readIORef nodes >>= \ n -> S.hPutStrLn S.stderr ("nodes " ++ show n) #-}
{-# COMPILE GHC bell = \ _ -> ring #-}

main : IO ⊤
main = interact (program bell)
