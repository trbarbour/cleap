{-# OPTIONS --cubical-compatible #-}

-- Isolated byte I/O. LF separates frames, every other byte is one code.
module Main where

open import Agda.Builtin.IO
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Unit
open import CA39O.Program

{-# FOREIGN GHC import qualified Data.ByteString as B #-}
{-# FOREIGN GHC import qualified Data.Text as T #-}
{-# FOREIGN GHC import qualified Data.Text.Encoding as E #-}
{-# FOREIGN GHC import qualified Data.Text.IO as Text #-}
{-# FOREIGN GHC import System.IO (stdin, stdout, hFlush) #-}
{-# FOREIGN GHC import System.Environment (getArgs) #-}
{-# FOREIGN GHC
data Frame a = Header !B.ByteString | Body !a !Int ![B.ByteString]

serve :: (T.Text -> a) -> (a -> T.Text -> a) -> (a -> Integer)
      -> (a -> T.Text -> T.Text) -> IO ()
serve begin push keep reply = do
  args <- getArgs
  let size = case args of
        ["byte"] -> 1
        ["seven"] -> 7
        _ -> 4096
      initial = Header B.empty
      add (Header b) s = Header (B.take 21 (B.append b (B.take 21 s)))
      add (Body a n bs) s =
        let next = push a (E.decodeLatin1 s)
            total = n + B.length s
        in if toInteger total > keep next
           then Body next 0 []
           else Body next total (if B.null s then bs else B.copy s : bs)
      end (Header b) = return (Body (begin (E.decodeLatin1 b)) 0 [])
      end (Body a _ bs) = do
        Text.putStr (reply a (E.decodeLatin1 (B.concat (reverse bs))))
        hFlush stdout
        return initial
      loop state = state `seq` do
        chunk <- B.hGetSome stdin size
        if B.null chunk then case state of
          Header b | B.null b -> return ()
          _ -> putStrLn "incomplete frame"
        else consume state chunk
      consume state chunk = case B.break (==10) chunk of
        (s, rest) | B.null rest -> loop (add state s)
                  | otherwise -> do
                      next <- end (add state s)
                      consume next (B.tail rest)
  loop initial
  #-}
postulate stream : {A : Set} → (String → A) → (A → String → A) → (A → Nat) →
                   (A → String → String) → IO ⊤
{-# COMPILE GHC stream = \ _ -> serve #-}

main : IO ⊤
main = stream begin push keep respond
