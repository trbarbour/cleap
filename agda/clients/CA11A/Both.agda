{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11A, the client with CA10B's right-first search as the second provider.
module CA11A.Both where

open import CA10A.Consumer using (provided)
open import CA10J.RightFirst using (right-first)
open import CA11A.Left using (leftmost)
open import CA11A.Requests
open import Agda.Builtin.String using (String)

rightmost : Provider
rightmost p n = provided _ (right-first p n)

program : String → String
program = serve leftmost rightmost
