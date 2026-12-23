{-# OPTIONS --cubical #-}

-- expect: SafeFlagPostulate
module Postulate where

open import Agda.Builtin.Nat

postulate zero-is-one : Nat
