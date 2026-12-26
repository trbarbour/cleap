{-# OPTIONS --cubical-compatible #-}

-- Step CA19K, the driver that times. It reads one line, and reads the texts of its session
-- one after the other, each as far as its last character. For each it notes the time that
-- passed and how much of it was spent on collections, outside GHC's heap, so that the notes
-- aren't live data. Then it prints the notes, in nanoseconds, and a checksum of all texts.
-- Its only postulate is input and output. It needs the option -T of GHC's runtime.
module Timed where

open import Agda.Builtin.IO
open import Agda.Builtin.List
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Unit
open import CA19K.Program using (serve)

{-# FOREIGN GHC import qualified Data.Text as T #-}
{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
{-# FOREIGN GHC import Data.Char (ord) #-}
{-# FOREIGN GHC import Data.Int (Int64) #-}
{-# FOREIGN GHC import Foreign.Marshal.Alloc (mallocBytes) #-}
{-# FOREIGN GHC import Foreign.Ptr (Ptr) #-}
{-# FOREIGN GHC import Foreign.Storable (peekElemOff, pokeElemOff) #-}
{-# FOREIGN GHC import GHC.Clock (getMonotonicTimeNSec) #-}
{-# FOREIGN GHC import GHC.Stats (getRTSStats, gc_elapsed_ns) #-}
{-# FOREIGN GHC
timed :: (T.Text -> [T.Text]) -> IO ()
timed f = do
  line <- T.getLine
  notes <- mallocBytes (16 * room) :: IO (Ptr Int64)
  (n, sum') <- walk notes 0 7 (f line)
  mapM_ (\ i -> do
    t <- peekElemOff notes (2 * i)
    g <- peekElemOff notes (2 * i + 1)
    putStrLn (show t ++ " " ++ show g)) [0 .. n - 1]
  putStrLn ("sum " ++ show sum')
  where
  room = 1000000 :: Int
  walk :: Ptr Int64 -> Int -> Int -> [T.Text] -> IO (Int, Int)
  walk notes n s ts = n `seq` s `seq` case ts of
    [] -> return (n, s)
    (t : rest)
      | n >= room -> error "too many requests"
      | otherwise -> do
          g0 <- gc_elapsed_ns <$> getRTSStats
          t0 <- getMonotonicTimeNSec
          let s' = T.foldl' (\ a c -> (31 * a + ord c) `mod` 1000000007) s t
          s' `seq` return ()
          t1 <- getMonotonicTimeNSec
          g1 <- gc_elapsed_ns <$> getRTSStats
          pokeElemOff notes (2 * n) (fromIntegral (t1 - t0))
          pokeElemOff notes (2 * n + 1) (fromIntegral (g1 - g0))
          walk notes (n + 1) s' rest
  #-}
postulate timed : (String → List String) → IO ⊤
{-# COMPILE GHC timed = timed #-}

main : IO ⊤
main = timed serve
