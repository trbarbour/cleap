{-# OPTIONS --cubical-compatible #-}

-- Step CA14B, an isolated driver: which parts of a tree does a compiled run demand?
-- The right child of `half` ends the program with an error as soon as anything looks
-- at it. The postulates are this child, input and output. demand.py runs the cases.
module Main where

open import Agda.Builtin.IO
open import Agda.Builtin.String
open import Kics.Base
open import Kics.Runtime
open import CA11F.Machine using (State; start; resume; collect)
open import CA11F.Work using (work)
open import CA14B.Policy
open import CA14B.Loop
open import CA14B.Controls using (steady; first; patience)

{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
postulate
  interact : (String → String) → IO ⊤
  broken   : {A : Set} → A
{-# COMPILE GHC interact = T.interact #-}
{-# COMPILE GHC broken = \ _ -> error "the right child was demanded" #-}

half : Tree Nat
half = choice [] (ret 1) broken

infixr 5 _&_
_&_ : String → String → String
_&_ = primStringAppend

list : List Nat → String
list []       = "."
list (v ∷ vs) = primShowNat v & list vs

shown : {P : Set} → Run Nat P → String
shown (last vs stopped _)       = list vs & " stopped"
shown (last vs (completed _) _) = list vs & " completed"
shown (vs ,, r)                 = list vs & " " & shown r

-- The first chunk with an answer, and nothing about the rest.
earliest : {P : Set} → Run Nat P → String
earliest (last vs _ _)    = list vs
earliest ([] ,, r)        = earliest r
earliest (vs@(_ ∷ _) ,, _) = list vs

-- The structural alternative: a number of rounds of one transition. Given CA11F's
-- `work` as this number, it is sure to be enough.
rounds : Nat → State Nat → String
rounds zero    σ = "incomplete"
rounds (suc k) σ = list (fst (collect (resume 1 σ))) & " " & rounds k (snd (collect (resume 1 σ)))

answer : String → String
answer "stop"     = shown (consume first 1 [] half)
answer "earliest" = earliest (consume (steady 0) 1 [] half)
answer "all"      = shown (consume (steady 0) 1 [] half)
answer "at-once"  = shown (consume (patience 0) 1 [] half)
answer "two"      = rounds 2 (start 1 [] half)
answer "enough"   = rounds (work (start 1 [] half)) (start 1 [] half)
answer _          = "no such case"

main : IO ⊤
main = interact answer
