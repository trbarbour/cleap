{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA9B. The client theorem for the program that is compiled. No program
-- imports this module.
module CA9B.ScriptProof where

open import Kics.Base
open import CA9B.Keys
open import CA9B.Contract
open import CA9B.Stores
open import CA9B.Laws
open import CA9B.Clients
open import CA9B.Normal
open import CA9B.Script
open import Agda.Builtin.String using (String)

same-output : (S T : Store Key Nat) → Lawful S → Lawful T → (cs : List Command) → output S cs ≡ output T cs
same-output S T lawS lawT cs rewrite from-empty S T _≟_ lawS lawT (client cs []) = refl

-- The three other working stores print what the lists print, for every script.
tables-print : ∀ cs → output (tables _≟_ Nat) cs ≡ output (lists _≟_ Nat) cs
tables-print = same-output _ _ (tables-lawful _≟_) (lists-lawful _≟_)

rows-print : ∀ cs → output (rows _≟_ (x ∷ y ∷ []) Nat) cs ≡ output (lists _≟_ Nat) cs
rows-print = same-output _ _ (rows-lawful _≟_ x-first) (lists-lawful _≟_)

normals-print : ∀ cs → output (normals _≟_ (x ∷ y ∷ []) Nat) cs ≡ output (lists _≟_ Nat) cs
normals-print = same-output _ _ (normals-lawful _≟_ x-first) (lists-lawful _≟_)

-- The faulty store doesn't.
appending-prints : output (appending _≟_ Nat) (write x 1 ∷ write x 2 ∷ []) ≡ "1-\n"
appending-prints = refl

lists-print : output (lists _≟_ Nat) (write x 1 ∷ write x 2 ∷ []) ≡ "2-\n"
lists-print = refl
