{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11A, the client with the runtime's left-first search on both sides.
module CA11A.Left where

open import CA10A.Consumer using (provided)
open import CA10J.RightFirst using (left-first)
open import CA11A.Requests
open import Agda.Builtin.String using (String)

leftmost : Provider
leftmost p n = provided _ (left-first p n)

program : String → String
program = serve leftmost leftmost
