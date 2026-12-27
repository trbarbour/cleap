{-# OPTIONS --cubical-compatible #-}

-- Step CA28Q, the second isolated driver: how many places all sessions of a tree have in
-- memory. Its postulate makes one copy of them with GHC's compact regions, which keep what is
-- shared and don't move, and counts the objects in it by their addresses. For each line it
-- prints the distinct places, the distinct objects, and their size in bytes.
module Held where

open import Agda.Builtin.IO
open import Agda.Builtin.List
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Unit
open import CA28Q.Program using (kept-sessions)

{-# FOREIGN GHC {-# LANGUAGE MagicHash, UnboxedTuples #-} #-}
{-# FOREIGN GHC
import qualified Data.Set as S
import qualified Data.Text as X
import qualified Data.Text.IO as T
import Data.Bits ((.&.), complement)
import Data.List (isPrefixOf)
import GHC.Compact (compactWithSharing, getCompact)
import GHC.Exts
import GHC.Exts.Heap (Box (..), GenClosure (..), allClosures, asBox, getBoxedClosureData)
import GHC.IO (IO (..))

address :: Box -> IO Word
address (Box a) = IO (\s -> case anyToAddr# a s of (# s', p #) -> (# s', W# (int2Word# (addr2Int# p)) #))

inWords :: Box -> Int
inWords (Box a) = I# (closureSize# a)

-- Pointers carry a tag in their last three bits.
counted :: a -> IO (Int, Int, Int)
counted x = do
  copy <- compactWithSharing x
  let go seen r [] = seen `seq` return r
      go seen (p, n, b) (c : cs) = do
        at <- (.&. complement 7) <$> address c
        if S.member at seen then go seen (p, n, b) cs else do
          d <- getBoxedClosureData c
          let place = case d of { ConstrClosure { name = k } | "C_read_" `isPrefixOf` k -> 1; _ -> 0 }
          go (S.insert at seen) (p + place, n + 1, b + 8 * inWords c) (allClosures d ++ cs)
  go S.empty (0, 0, 0) [asBox (getCompact copy)]

report :: (X.Text -> [a]) -> IO ()
report f = do
  input <- T.getContents
  mapM_ (\x -> counted x >>= \(p, n, b) -> putStrLn (unwords (map show [p, n, b]))) (f input)
#-}
postulate measured : {A : Set} → (String → List A) → IO ⊤
{-# COMPILE GHC measured = \ _ f -> report f #-}

main : IO ⊤
main = measured kept-sessions
