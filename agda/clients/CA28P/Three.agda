{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28P, the part that runs: how many different tuples three blocks show together. The
-- tuples that two of them show, and those that all three show, are each those of one joint block
-- (CA27F). So seven numbers of CA24K's are enough: three blocks, three pairs and the triple. No
-- tuple is listed, and no proof is here.
module CA28P.Three where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA15C.Finite using (size)
open import CA27F.Union using (Block ; names ; says ; joint ; tuples)

private variable
  j : Nat

-- What all three show. The pair is joined once more, so the names are those of all three, side by side.
triple : Block j → Block j → Block j → Block j
triple a b c = joint (joint a b) c

record Numbers : Set where
  constructor numbers
  field
    first second third                 : Nat
    first-second first-third second-third : Nat
    all-three                          : Nat
open Numbers public

alone pairs : Numbers → Nat
alone n = (first n + second n) + third n
pairs n = (first-second n + first-third n) + second-third n

-- A tuple of just one block is counted once. One of two blocks is counted twice, and taken off
-- once. One of all three is counted three times, taken off three times, and added again.
any-of : Numbers → Nat
any-of n = (alone n + all-three n) - pairs n

numbers-of : Block j → Block j → Block j → Numbers
numbers-of a b c = numbers (tuples a) (tuples b) (tuples c) (tuples (joint a b)) (tuples (joint a c)) (tuples (joint b c)) (tuples (triple a b c))

in-any : Block j → Block j → Block j → Nat
in-any a b c = any-of (numbers-of a b c)

-- How much is solved for a block: its names, and its conditions
extent : Block j → Nat × Nat
extent a = names a , size (says a)
