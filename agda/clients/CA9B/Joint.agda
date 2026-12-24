{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA9B. Why agreement key by key isn't enough for a store of constraints. A
-- state here is a condition on the values of both keys. `linked` says that they are
-- equal, and `free` says nothing. Each key alone may have the same values in both.
module CA9B.Joint where

open import Kics.Base
open import CA9B.Keys
open import CA9B.Clients using (sym; _then_)

Assignment : Set
Assignment = Key → Bool

Constraints : Set₁
Constraints = Assignment → Set

free linked : Constraints
free   _ = ⊤
linked a = a x ≡ a y

-- A constraint is added to those that are there.
_with-value_at_ : Constraints → Bool → Key → Constraints
(C with-value b at k) a = C a × (a k ≡ b)

-- Some solution gives this key this value: all that a lookup could report.
Possible : Constraints → Key → Bool → Set
Possible C k b = Σ Assignment λ a → C a × (a k ≡ b)

SameKeyByKey : Constraints → Constraints → Set
SameKeyByKey C D = (k : Key) (b : Bool) → (Possible C k b → Possible D k b) × (Possible D k b → Possible C k b)

agree-alone : SameKeyByKey linked free
agree-alone k b = (λ { (a , _ , p) → a , tt , p }) , λ _ → (λ _ → b) , refl , refl

-- Their joint solutions differ.
apart : Assignment
apart x = true
apart y = false

free-allows : free apart
free-allows = tt

linked-refuses : linked apart → ⊥
linked-refuses ()

-- And one more constraint makes the difference visible at a single key, so this
-- agreement isn't kept by the operation that adds one.
not-kept : SameKeyByKey (linked with-value true at x) (free with-value true at x) → ⊥
not-kept same with snd (same y false) (apart , (tt , refl) , refl)
... | _ , (x≡y , x≡true) , y≡false with sym x≡true then x≡y then y≡false
...   | ()
