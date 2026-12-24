{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA9B. Two clients, and the client theorem used on them. Nothing is proved
-- about either client by itself.
module CA9B.Examples where

open import Kics.Base
open import CA9B.Keys
open import CA9B.Contract
open import CA9B.Stores
open import CA9B.Laws
open import CA9B.Clients
open import CA9B.Normal

module L = Store (lists _≟_ Nat)
module T = Store (tables _≟_ Nat)

-- A read decides whether there is a write.
guarded : Client Key Nat (Maybe Nat)
guarded = ask x λ where
  (just 1) → put y 2 (ask y done)
  _        → ask y done

-- A read decides what is written, and which key is read last.
exchange : Client Key Nat (Maybe Nat)
exchange = ask x λ where
  nothing  → ask y done
  (just v) → ask y λ where
    nothing  → put y v (ask x done)
    (just w) → put x w (put y v (ask y done))

guarded-same : (s : L.State) (t : T.State) → Agree (lists _≟_ Nat) (tables _≟_ Nat) s t
             → (fst (run (lists _≟_ Nat) guarded s) ≡ fst (run (tables _≟_ Nat) guarded t))
             × Agree (lists _≟_ Nat) (tables _≟_ Nat) (snd (run (lists _≟_ Nat) guarded s)) (snd (run (tables _≟_ Nat) guarded t))
guarded-same = same-run _ _ _≟_ (lists-lawful _≟_) (tables-lawful _≟_) guarded

exchange-same : (s : L.State) (t : T.State) → Agree (lists _≟_ Nat) (tables _≟_ Nat) s t
              → (fst (run (lists _≟_ Nat) exchange s) ≡ fst (run (tables _≟_ Nat) exchange t))
              × Agree (lists _≟_ Nat) (tables _≟_ Nat) (snd (run (lists _≟_ Nat) exchange s)) (snd (run (tables _≟_ Nat) exchange t))
exchange-same = same-run _ _ _≟_ (lists-lawful _≟_) (tables-lawful _≟_) exchange

-- Other stores need their laws and nothing more.
rows-too : {A : Set} (c : Client Key Nat A)
         → fst (run (rows _≟_ (Enumeration.keys x-first) Nat) c (blank (Enumeration.keys x-first))) ≡ fst (run (lists _≟_ Nat) c [])
rows-too = from-empty _ _ _≟_ (rows-lawful _≟_ x-first) (lists-lawful _≟_)

normals-too : {A : Set} (c : Client Key Nat A) → fst (run (normals _≟_ (Enumeration.keys x-first) Nat) c []) ≡ fst (run (lists _≟_ Nat) c [])
normals-too = from-empty _ _ _≟_ (normals-lawful _≟_ x-first) (lists-lawful _≟_)

-- Both branches of each client are reached.
taken : fst (run (lists _≟_ Nat) guarded ((x , 1) ∷ [])) ≡ just 2
taken = refl

not-taken : fst (run (lists _≟_ Nat) guarded ((x , 3) ∷ [])) ≡ nothing
not-taken = refl

exchanged : fst (run (lists _≟_ Nat) exchange ((x , 1) ∷ (y , 2) ∷ [])) ≡ just 1
exchanged = refl

-- The same script on the table that this list denotes
moved-up : fst (run (tables _≟_ Nat) exchange (find _≟_ ((x , 1) ∷ (y , 2) ∷ []))) ≡ just 1
moved-up = refl
