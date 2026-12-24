{-# OPTIONS --safe --cubical-compatible #-}

-- What the compiled clients of step CA8 share: reading a request and printing the
-- status and the list. A request is `u <n> <fuel>` for `upTo n`, or `z <fuel>` for
-- the pair of zeros that is yielded twice. Each client gets the search itself from
-- the interface that it tests.
module Asking where

open import Kics.Base
open import Kics.Runtime using (Outcome; outcome; exhausted; cut)
open import Meaning.Demand using (Ty; nat; _⊗_; Val)
open import Search.Programs using (Query; up-to; two-zeros; type)
open import Agda.Builtin.Char using (Char; primIsDigit; primCharToNat)
open import Agda.Builtin.Nat using (_*_; _-_)
open import Agda.Builtin.String

-- The number at the front, and what follows its last digit.
number : List Char → Maybe (Nat × List Char)
number []       = nothing
number (c ∷ cs) with primIsDigit c
... | false = nothing
... | true  = just (digits (value c) cs)
  where
  value : Char → Nat
  value c = primCharToNat c - 48
  digits : Nat → List Char → Nat × List Char
  digits n [] = n , []
  digits n (d ∷ ds) with primIsDigit d
  ... | true  = digits (n * 10 + value d) ds
  ... | false = n , d ∷ ds

last : List Char → Maybe Nat
last cs with number cs
... | just (n , [])        = just n
... | just (n , '\n' ∷ []) = just n
... | _                    = nothing

Request : Set
Request = Query × Nat

request : List Char → Maybe Request
request ('z' ∷ ' ' ∷ cs) with last cs
... | just fuel = just (two-zeros , fuel)
... | nothing   = nothing
request ('u' ∷ ' ' ∷ cs) with number cs
... | nothing = nothing
... | just (n , ' ' ∷ ds) with last ds
...   | just fuel = just (up-to n , fuel)
...   | nothing   = nothing
request ('u' ∷ ' ' ∷ cs) | just (n , _) = nothing
request _ = nothing

infixr 5 _&_
_&_ : String → String → String
_&_ = primStringAppend

showValue : (τ : Ty) → Val τ → String
showValue nat     n       = primShowNat n
showValue (σ ⊗ τ) (a , b) = "(" & showValue σ a & "," & showValue τ b & ")"

showAll : (τ : Ty) → List (Val τ) → String
showAll τ []       = "\n"
showAll τ (v ∷ vs) = " " & showValue τ v & showAll τ vs

showOutcome : (τ : Ty) → Outcome (Val τ) → String
showOutcome τ (outcome vs exhausted) = "exhausted" & showAll τ vs
showOutcome τ (outcome vs cut)       = "cut" & showAll τ vs

answerWith : ((q : Query) → Nat → Outcome (Val (type q))) → String → String
answerWith find input with request (primStringToList input)
... | nothing         = "not a request\n"
... | just (q , fuel) = showOutcome (type q) (find q fuel)
