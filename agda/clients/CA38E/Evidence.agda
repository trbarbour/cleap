{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38E, what computes: a book of evidence. An entry says that five members, a set of them, share at least so many things. Each set has one
-- entry, whatever the order in which the five were given. A second number for the same set replaces the first if it is larger.
--
-- The entries that have one member in common, the pivot, may be added. `best` takes the pivot with the greatest total. Nothing is solved.
module CA38E.Evidence where

open import Kics.Base
open import CA13D.Arithmetic using (choose)
open import CA13H.Language using (Val ; Var ; look)
open import CA30E.Grow using (everyone)
open import CA30R.Ledger using (larger)
open import CA34H.Cliques using (names)
open import CA36E.Quads using (Five ; five)
open import CA37F.Anchor using (Found ; found)
open import CA38E.Subsets using (set-of)

private variable
  n : Nat

Entry Book : Nat → Set
Entry n = Val n × Nat
Book n  = List (Entry n)

key : Five n → Val n
key (five a b c e o) = set-of (a ∷ b ∷ c ∷ e ∷ o ∷ [])

-- What CA37F's search gives
entry : Found n → Entry n
entry (found f k) = key f , suc k

equal : Val n → Val n → Bool
equal {zero}  _           _           = true
equal {suc n} (S , true)  (T , true)  = equal S T
equal {suc n} (S , false) (T , false) = equal S T
equal {suc n} (S , true)  (T , false) = false
equal {suc n} (S , false) (T , true)  = false

note : Entry n → Book n → Book n
note (S , e) []            = (S , e) ∷ []
note (S , e) ((T , f) ∷ b) = choose (equal S T) ((T , larger f e) ∷ b) ((T , f) ∷ note (S , e) b)

-- A stream, or the next part of one
take-in : List (Entry n) → Book n → Book n
take-in []       b = b
take-in (e ∷ es) b = take-in es (note e b)

-- What the book says of a set so far. Nothing known is 0.
said : Val n → Book n → Nat
said S []            = 0
said S ((T , f) ∷ b) = choose (equal S T) f (said S b)

total : Book n → Nat
total []            = 0
total ((_ , e) ∷ b) = e + total b

through : Var n → Book n → Book n
through     i []            = []
through {n} i ((S , e) ∷ b) = choose (look n S i) ((S , e) ∷ through i b) (through i b)

pivot : Var n → Book n → Nat
pivot i b = total (through i b)

greatest : (Var n → Nat) → List (Var n) → Nat
greatest f []       = 0
greatest f (i ∷ is) = larger (f i) (greatest f is)

best : Book n → Nat
best {n} b = greatest (λ i → pivot i b) (names (everyone n))

-- For comparison: the largest entry alone
single : Book n → Nat
single []            = 0
single ((_ , e) ∷ b) = larger e (single b)
