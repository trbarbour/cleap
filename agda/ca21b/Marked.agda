{-# OPTIONS --cubical-compatible #-}

-- Step CA21B, the driver that looks at what is held, and isn't timed. After each page it
-- drops the page's text, makes a major collection and prints the bytes that are live then,
-- on a line of their own. The rest of the pages is what the client still has. Its only
-- postulate is input and output. It needs the option -T of GHC's runtime.
module Marked where

open import Agda.Builtin.IO
open import Agda.Builtin.List
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Unit
open import CA21B.Program using (serve-line)

{-# FOREIGN GHC import qualified Data.Text as T #-}
{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
{-# FOREIGN GHC import GHC.Stats (getRTSStats, gc, gcdetails_live_bytes) #-}
{-# FOREIGN GHC import System.Mem (performMajorGC) #-}
{-# FOREIGN GHC
between :: (T.Text -> [T.Text]) -> IO ()
between f = T.getLine >>= walk . f
  where
  walk [] = return ()
  walk (t : rest) = do
    T.length t `seq` performMajorGC
    live <- gcdetails_live_bytes . gc <$> getRTSStats
    print live
    walk rest
  #-}
postulate between : (String → List String) → IO ⊤
{-# COMPILE GHC between = between #-}

main : IO ⊤
main = between serve-line
