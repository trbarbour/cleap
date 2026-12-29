{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33D, what computes: a test whether a ledger already tells the exact number of the union.
-- Given is a class for each member, one of three. If any two members of a class are known to be apart,
-- no tuple is in four members, and then
--
--   the union  =  (all single members + all triples) - all pairs.
--
-- Only pairs and triples of members from different classes can have something in common, so only these
-- are read. There are three answers: the number, or the members of one class that aren't known to be
-- apart, or the questions that the ledger has no exact answer to. Nothing is solved here. The classes
-- are a claim of the caller. They are checked, against the ledger only.

module CA33D.Classes where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA13D.Arithmetic using (choose)
open import CA13H.Language using (Var)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (everyone)
open import CA30R.Ledger
open import CA30R.Spend using (Question ; pair ; triple)
open import CA31E.Resume using (unasked)
open import CA32P.Escape using (known ; exactly)

private variable
  m n : Nat

data Class : Set where
  first second third : Class

one-class : Class → Class → Bool
one-class first  first  = true
one-class second second = true
one-class third  third  = true
one-class _      _      = false

------------------------------------------------------------------------
-- 1. The names with their classes, and which questions are needed

Named : Nat → Set
Named n = Var n × Class

named : Family (Var n) m → Family Class m → Family (Named n) m
named {m = zero}  _        _        = tt
named {m = suc m} (is , i) (cs , c) = named is cs , (i , c)

-- The earlier ones of another class than the new one
partners : Family (Named n) m → Named n → List (Question n)
partners {m = zero}  _              _       = []
partners {m = suc m} (ms , (a , c)) (b , e) = choose (one-class c e) (partners ms (b , e)) (pair a b ∷ partners ms (b , e))

needed-pairs : Family (Named n) m → List (Question n)
needed-pairs {m = zero}  _        = []
needed-pairs {m = suc m} (ms , i) = partners ms i ++ needed-pairs ms

-- The earlier ones of the third class, for two members of two classes
thirds-for : Family (Named n) m → Named n → Named n → List (Question n)
thirds-for {m = zero}  _              _       _       = []
thirds-for {m = suc m} (ms , (a , c)) (b , e) (g , h) =
  choose (one-class c e) (thirds-for ms (b , e) (g , h)) (choose (one-class c h) (thirds-for ms (b , e) (g , h)) (triple a b g ∷ thirds-for ms (b , e) (g , h)))

triples-with : Family (Named n) m → Named n → List (Question n)
triples-with {m = zero}  _        _ = []
triples-with {m = suc m} (ms , i) j = choose (one-class (snd i) (snd j)) (triples-with ms j) (thirds-for ms i j ++ triples-with ms j)

needed-triples : Family (Named n) m → List (Question n)
needed-triples {m = zero}  _        = []
needed-triples {m = suc m} (ms , i) = triples-with ms i ++ needed-triples ms

------------------------------------------------------------------------
-- 2. The members of one class that aren't known to be apart: their high number isn't 0.

Two-of : Nat → Set
Two-of n = Var n × Var n

is-zero : Nat → Bool
is-zero zero    = true
is-zero (suc _) = false

module _ (t : Ledger n) where

  shares-with : Family (Named n) m → Named n → List (Two-of n)
  shares-with {m = zero}  _              _       = []
  shares-with {m = suc m} (ms , (a , c)) (b , e) =
    choose (one-class c e) (choose (is-zero (high (look t a b))) (shares-with ms (b , e)) ((a , b) ∷ shares-with ms (b , e))) (shares-with ms (b , e))

  unproved : Family (Named n) m → List (Two-of n)
  unproved {m = zero}  _        = []
  unproved {m = suc m} (ms , i) = shares-with ms i ++ unproved ms

------------------------------------------------------------------------
-- 3. Reading the numbers

record Reading (n : Nat) : Set where
  constructor reading
  field
    amount  : Nat                  -- of those that are known
    missing : List (Question n)
open Reading public

module _ (ns : Family Nat n) (t : Ledger n) where

  -- With whether it still needs a solve. An answer that follows from others counts too, and so
  -- does an empty pair in a triple.
  one-more-read : Question n → Reading n → Bool → Reading n
  one-more-read q (reading v qs) true  = reading v (q ∷ qs)
  one-more-read q (reading v qs) false = reading (v + known ns t q) qs

  read : List (Question n) → Reading n
  read []       = reading 0 []
  read (q ∷ qs) = one-more-read q (read qs) (unasked ns t q)

all-singles : Family Nat m → Nat
all-singles {zero}  _        = 0
all-singles {suc m} (ns , k) = all-singles ns + k

------------------------------------------------------------------------
-- 4. The answer

data Verdict (n : Nat) : Set where
  number-is : Nat → Verdict n
  together  : Two-of n → List (Two-of n) → Verdict n         -- of one class, and not known to be apart
  lacking   : Question n → List (Question n) → Verdict n     -- without an exact answer

decided : Nat → List (Two-of n) → (pairs triples : Reading n) → Verdict n
decided s (p ∷ ps) _                    _                    = together p ps
decided s []       (reading p (q ∷ qs)) (reading _ rs)       = lacking q (qs ++ rs)
decided s []       (reading p [])       (reading _ (r ∷ rs)) = lacking r rs
decided s []       (reading p [])       (reading t [])       = number-is ((s + t) - p)

with-classes : Family Class n → Family (Named n) n
with-classes {n} = named (everyone n)

verdict : Family Class n → Family Nat n → Ledger n → Verdict n
verdict cs ns t = from (with-classes cs)
  where
  from : Family (Named _) _ → Verdict _
  from ms = decided (all-singles ns) (unproved t ms) (read ns t (needed-pairs ms)) (read ns t (needed-triples ms))

-- Limits that were safe stay as they are without a number.
closed-by : Verdict n → Limits → Limits
closed-by (number-is u)  k = exactly u
closed-by (together _ _) k = k
closed-by (lacking _ _)  k = k
