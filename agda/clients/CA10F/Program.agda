{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10F, the compiled workload as a function from a request to what is printed.
-- A request is `<member> <mode> <n> <fuel>`. The members are those of `Family`, and
-- `m` for `mapped-first`. The mode `r` prints the status and every answer in order;
-- `v` looks at every number and prints the status, how many answers there are, and
-- the sum of their numbers. No proof is imported.
module CA10F.Program where

open import Kics.Base
open import Kics.Runtime using (Outcome; outcome; Status; exhausted; cut)
open import Meaning.Demand using (Ty; nat; _⊗_; Val)
open import Asking using (number; last; showValue; showAll; showOutcome; _&_)
open import CA10F.Workload hiding (program)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Strict using (primForce)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

data Member : Set where
  of     : Family → Member
  mapped : Member

data Mode : Set where
  render values : Mode

member : Char → Maybe Member
member 't' = just (of full)
member 'f' = just (of lazy-first)
member 's' = just (of lazy-second)
member 'i' = just (of independent)
member 'u' = just (of chain)
member 'm' = just mapped
member _   = nothing

mode : Char → Maybe Mode
mode 'r' = just render
mode 'v' = just values
mode _   = nothing

amount : (τ : Ty) → Val τ → Nat
amount nat     n       = n
amount (σ ⊗ τ) (a , b) = amount σ a + amount τ b

-- Both numbers are brought to a value at each step, so that no work is left over.
totals : (τ : Ty) → List (Val τ) → Nat → Nat → Nat × Nat
totals τ []       count sum = count , sum
totals τ (v ∷ vs) count sum = primForce (suc count) λ c → primForce (sum + amount τ v) λ s → totals τ vs c s

showStatus : Status → String
showStatus exhausted = "exhausted"
showStatus cut       = "cut"

show : (τ : Ty) → Mode → Outcome (Val τ) → String
show τ render o              = showOutcome τ o
show τ values (outcome vs s) with totals τ vs 0 0
... | count , sum = showStatus s & " " & primShowNat count & " " & primShowNat sum & "\n"

answer : Member → Mode → Nat → Nat → String
answer (of f) m n fuel = show (type f) m (result f n fuel)
answer mapped m n fuel = show nat m (mapped-result n fuel)

program : String → String
program input = read (primStringToList input)
  where
  numbers : Maybe Member → Maybe Mode → List Char → String
  numbers (just f) (just m) cs with number cs
  ... | nothing = "not a request\n"
  ... | just (n , ' ' ∷ ds) with last ds
  ...   | just fuel = answer f m n fuel
  ...   | nothing   = "not a request\n"
  numbers (just f) (just m) cs | just (n , _) = "not a request\n"
  numbers _ _ cs = "not a request\n"

  read : List Char → String
  read (f ∷ ' ' ∷ m ∷ ' ' ∷ cs) = numbers (member f) (mode m) cs
  read _                        = "not a request\n"
