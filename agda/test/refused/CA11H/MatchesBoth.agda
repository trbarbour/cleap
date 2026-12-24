{-# OPTIONS --safe --cubical-compatible #-}

-- A limit of the generator: the usual test for equal numbers matches on two arguments. So the guard subtracts.
-- expect: GenericDocError
-- because: more than one argument is matched
module CA11H.MatchesBoth where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime
open import Kics.Examples
open import Link.Certify
open import CA11H.Workload

unless : Nat → Nat
unless zero    = 0
unless (suc _) = failure

equal : Nat → Nat → Nat
equal zero    zero    = 0
equal zero    (suc _) = failure
equal (suc _) zero    = failure
equal (suc m) (suc n) = equal m n

unquoteDecl unlessᴸ unlessᴱ R-unless = certify coin-links (quote unless) unlessᴸ unlessᴱ R-unless          -- accepted
unquoteDecl equalᴸ equalᴱ R-equal = certify R-unless (quote equal) equalᴸ equalᴱ R-equal
