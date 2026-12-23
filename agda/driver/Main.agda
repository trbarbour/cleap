{-# OPTIONS --cubical-compatible #-}

-- The external test driver, and the only unsafe module: it postulates
-- `putStrLn`. It prints what the verified fragment computed and decides
-- nothing; scripts/check.sh compares its output with expected/.
module Main where

open import Kics.Base
open import Kics.Runtime
open import Kics.Examples
open import Kics.Tests using (nat; generated)
open import Agda.Builtin.IO
open import Agda.Builtin.String

{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
postulate putStrLn : String → IO ⊤
{-# COMPILE GHC putStrLn = T.putStrLn #-}

infixr 5 _&_
_&_ : String → String → String
_&_ = primStringAppend

showPair : Nat × Nat → String
showPair (a , b) = "(" & primShowNat a & "," & primShowNat b & ")"

words : {A : Set} → (A → String) → List A → String
words f []       = ""
words f (x ∷ xs) = " " & f x & words f xs

line : {A : Set} → String → (A → String) → Outcome A → String
line name f (outcome xs exhausted) = name & " exhausted" & words f xs & "\n"
line name f (outcome xs cut)       = name & " cut" & words f xs & "\n"

numbers : String → Nat → (Supply → Natᴸ) → String
numbers name n f = line name primShowNat (search n [] (nat f))

answersText : String
answersText =
    numbers "coin" 9 coinᴸ
  & numbers "let-x=coin-in-x+x" 9 sharedCoinᴸ
  & numbers "coin+coin" 9 freshCoinsᴸ
  & numbers "ignore-coin" 9 ignoredCoinᴸ
  & numbers "ignore-failure" 9 ignoredFailureᴸ
  & line "let-x=coin-in-(x,x)" showPair (search 9 [] (observePair (sharedPairᴸ [])))
  & numbers "let-x=failure-in-1" 9 unusedFailureᴸ
  & line "(coin,coin)" showPair (search 9 [] (observePair (freshPairᴸ [])))
  & line "let-x=(0?0)-in-(x,x)" showPair (search 9 [] (observePair (twoWayPairᴸ [])))
  & numbers "double-coin" 9 sharedByCallᴸ
  & numbers "twice-coin" 9 doubleRecᴸ
  & numbers "upTo-3" 9 upToThreeᴸ
  & numbers "coin+failure" 9 failedSumᴸ
  & numbers "coin-without-fuel" 0 coinᴸ
  & numbers "upTo-3-fuel-2" 2 upToThreeᴸ

all : List String → String
all []       = ""
all (s ∷ ss) = "\n" & s & all ss

main : IO ⊤
main = putStrLn (answersText & "-- generated" & all generated)
