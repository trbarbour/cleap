{-# OPTIONS --cubical-compatible #-}

-- Step CA9A, an isolated run (agda/ca9a/run.sh): the maps of clients/CA9A, compiled from their one definition. The
-- program reads `<route> <x> <y> <times>`. Its only postulate is input and output.
module Main where

open import Agda.Builtin.IO
open import Agda.Builtin.String using (String; primShowNat; primStringAppend; primStringEquality)
open import Kics.Base
open import Kics.Bag using (cong; sym; trans)
open import CA9A.Naturals

{-# FOREIGN GHC import qualified Data.Text as T #-}
postulate withInput : (String → Nat → Nat → Nat → String) → IO ⊤
{-# FOREIGN GHC
answerLine :: (T.Text -> Integer -> Integer -> Integer -> T.Text) -> String -> IO ()
answerLine f l = case words l of
  [r, x, y, n] -> putStrLn (T.unpack (f (T.pack r) (read x) (read y) (read n)))
  _            -> error "expected: route x y times"
#-}
{-# COMPILE GHC withInput = \ f -> getContents >>= mapM_ (answerLine f) . lines #-}

times : Nat → (Bin → Bin) → Bin → Bin
times zero    f b = b
times (suc n) f b = f (times n f b)

-- Adding y, natively, and by way of Peano numbers with the derived comparisons there and back.
native there-and-back : Bin → Bin → Bin
native c b = c ⊕ b
there-and-back c b = toBin (toNat c + toNat b)

same : (c b : Bin) → there-and-back c b ≡ native c b
same c b = trans (cong toBin (sym (toNat-⊕ c b))) (Kics.Bag.to-from nat≅bin (c ⊕ b))

spelled : Bin → String
spelled e       = ""
spelled (one b) = primStringAppend "1" (spelled b)
spelled (two b) = primStringAppend "2" (spelled b)

program : String → Nat → Nat → Nat → String
program route x y n with primStringEquality route "native" | primStringEquality route "peano"
                       | primStringEquality route "decode" | primStringEquality route "derived"
... | true | _ | _ | _ = spelled (times n (native (toBin y)) (toBin x))
... | _ | true | _ | _ = spelled (times n (there-and-back (toBin y)) (toBin x))
... | _ | _ | true | _ = primShowNat (decode (times n (λ b → b ⊕ b) (toBin x)))
... | _ | _ | _ | true = primShowNat (toNat  (times n (λ b → b ⊕ b) (toBin x)))
... | _ | _ | _ | _    = spelled (encode x)

main : IO ⊤
main = withInput program
