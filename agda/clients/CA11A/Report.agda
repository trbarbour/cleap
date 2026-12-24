{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11A: what the compiled client prints, and how it reads numbers. The report on
-- two providers and one value is
--
--   <first outcome> ; <second outcome> ; places of the first's answers in the second ; common total ; the first about the value ; the second
module CA11A.Report where

open import Kics.Base
open import Kics.Runtime using (Outcome; outcome; exhausted; cut)
open import Meaning.Demand using (Ty; nat; _⊗_; Exp; ∅; Val)
open import CA10A.Consumer
open import CA11A.Consumer
open import Agda.Builtin.Char using (Char; primIsDigit; primCharToNat)
open import Agda.Builtin.Nat using (_*_; _-_)
open import Agda.Builtin.String

infixr 5 _&_
_&_ : String → String → String
_&_ = primStringAppend

showValue : (τ : Ty) → Val τ → String
showValue nat     n       = primShowNat n
showValue (σ ⊗ τ) (a , b) = "(" & showValue σ a & "," & showValue τ b & ")"

showAll : {A : Set} → (A → String) → List A → String
showAll f []       = ""
showAll f (a ∷ as) = " " & f a & showAll f as

showOutcome : (τ : Ty) → Outcome (Val τ) → String
showOutcome τ (outcome vs exhausted) = "exhausted" & showAll (showValue τ) vs
showOutcome τ (outcome vs cut)       = "cut" & showAll (showValue τ) vs

showPlaces : Maybe (List Nat) → String
showPlaces (just ns) = "at" & showAll primShowNat ns
showPlaces nothing   = "no places"

showTotal : {P : Nat → Set} → Maybe (Σ Nat P) → String
showTotal (just (n , _)) = "total " & primShowNat n
showTotal nothing        = "no total"

showVerdict : {τ : Ty} {e : Exp ∅ τ} {v : Val τ} → Verdict {τ} e v → String
showVerdict (present _) = "present"
showVerdict (absent′ _) = "absent"
showVerdict unknown     = "unknown"

report : {τ : Ty} {e : Exp ∅ τ} → Provided {τ} e → Provided {τ} e → Val τ → String
report {τ} {e} p q v = showOutcome τ (result p) & " ; " & showOutcome τ (result q) & " ; " & showPlaces (places p q)
  & " ; " & showTotal (common-total p q) & " ; " & showVerdict {τ} {e} (ask p v) & " ; " & showVerdict {τ} {e} (ask q v) & "\n"

-- The numbers in a line, whatever stands between them.
numbers : List Char → List Nat
numbers = outside
  where
  value : Char → Nat
  value c = primCharToNat c - 48
  outside : List Char → List Nat
  inside  : Nat → List Char → List Nat
  outside []       = []
  outside (c ∷ cs) with primIsDigit c
  ... | true  = inside (value c) cs
  ... | false = outside cs
  inside n []       = n ∷ []
  inside n (c ∷ cs) with primIsDigit c
  ... | true  = inside (n * 10 + value c) cs
  ... | false = n ∷ outside cs

answering : (List Nat → Maybe String) → String → String
answering f input = go (f (numbers (primStringToList input)))
  where
  go : Maybe String → String
  go (just s) = s
  go nothing  = "not a request\n"
