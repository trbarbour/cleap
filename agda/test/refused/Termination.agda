{-# OPTIONS --safe --cubical --guardedness #-}

-- expect: TerminationIssue
module Termination where

open import Agda.Builtin.Nat

loop : Nat → Nat
loop n = loop n
