{-# OPTIONS --cubical-compatible #-}

-- The external test driver, and the only unsafe module: it postulates
-- `putStrLn`. It prints what the verified fragment computed and decides
-- nothing; scripts/check.sh compares its output with expected/.
module Main where

open import Kics.Base
open import Kics.Runtime
open import Kics.Examples
open import Kics.Lift using (if_then_else_)
open import Kics.Tests using (natTree; generated; sourceTerms; associations)
open import Orders using (i; j; moved)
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
numbers name n f = line name primShowNat (search n [] (natTree f))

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
  & numbers "shared-1" 9 sharedOnceᴸ
  & numbers "weigh-1-(0?3)" 9 weighedᴸ
  & numbers "let-x=fresh-coin-in-x+x" 9 letFreshᴸ
  & numbers "bind-x=fresh-coin-in-x+x" 9 boundFreshᴸ
  & line "let-x=coin-in-(fresh-coin,x)" showPair (search 9 [] (observePair (orderedPairᴸ [])))
  & numbers "again-coin" 9 againAloneᴸ
  & numbers "other-coin" 9 otherAloneᴸ
  & line "let-x=coin-in-(x,again-x)" showPair (search 9 [] (observePair (withAgainᴸ [])))
  & line "let-x=coin-in-(x,other-x)" showPair (search 9 [] (observePair (withOtherᴸ [])))
  & line "let-x=coin-in-(x,double-x)" showPair (search 9 [] (observePair (withDoubleᴸ [])))
  & line "let-x=coin-in-(other-x,fresh-other-x)" showPair (search 9 [] (observePair (twoOthersᴸ [])))
  & numbers "suc-failure" 9 sucFailureᴸ
  & numbers "isZero-(suc-failure)" 9 zeroTestᴸ
  & numbers "isZero-failure" 9 failedTestᴸ
  & numbers "upTo-2" 9 upToTwoᴸ
  & numbers "upTo-(suc-failure)" 9 upToFailedᴸ
  & numbers "shared-2" 9 sharedTwiceᴸ
  & line "let-x=coin-in-(x,upTo-(suc-x))" showPair (search 9 [] (observePair (rankedᴸ [])))
  & line "let-x=coin-in-(upTo-(suc-x),x)" showPair (search 9 [] (observePair (rankedLastᴸ [])))
  & line "slots-coin-fresh-fresh" showPair (search 9 [] (observePair (slottedᴸ [])))
  & numbers "let-x=coin-in-let-y=fresh-coin-in-x" 9 outerOfTwoᴸ
  & numbers "let-x=coin-in-let-y=fresh-coin-in-y" 9 innerOfTwoᴸ
  & "moved-test-left-i " & (if moved i then "yes" else "no") & "\n"
  & "moved-test-left-j " & (if moved j then "yes" else "no") & "\n"
  & numbers "coin-without-fuel" 0 coinᴸ
  & numbers "upTo-3-fuel-2" 2 upToThreeᴸ

all : List String → String
all []       = ""
all (s ∷ ss) = "\n" & s & all ss

main : IO ⊤
main = putStrLn (answersText & "-- generated" & all generated & all sourceTerms & "\n" & associations)
