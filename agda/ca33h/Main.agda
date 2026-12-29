{-# OPTIONS --cubical-compatible #-}

-- Step CA33H, the isolated driver, and its only postulate: input and output. What it runs is
-- `CA33H.Program.program`, a function from the input to the pieces that are printed. A piece is
-- written as soon as it is made, and nothing keeps it. With the argument `retain` all pieces are
-- made first and kept, and then written. The time from the start of the program to the first
-- piece, once it is flushed, goes to the standard error in nanoseconds.
module Main where

open import Agda.Builtin.IO
open import Agda.Builtin.List using (List)
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Unit
open import CA33H.Program using (program)

{-# FOREIGN GHC
import qualified Control.Exception as E
import qualified Data.Text as T
import qualified Data.Text.IO as T
import qualified GHC.Clock as C
import qualified System.Environment as S
import qualified System.IO as I

written :: (T.Text -> [T.Text]) -> IO ()
written f = do
  start <- C.getMonotonicTimeNSec
  options <- S.getArgs
  I.hSetBuffering I.stdout (I.BlockBuffering Nothing)
  input <- T.getContents
  if options == ["retain"]
    then do
      let pieces = f input
      mapM_ E.evaluate pieces
      out start pieces
    else out start (f input)
  where
    out _ [] = return ()
    out start (piece : pieces) = do
      T.putStr piece
      I.hFlush I.stdout
      now <- C.getMonotonicTimeNSec
      mapM_ T.putStr pieces
      I.hPutStrLn I.stderr (show (now - start))
#-}
postulate written : (String → List String) → IO ⊤
{-# COMPILE GHC written = written #-}

main : IO ⊤
main = written program
