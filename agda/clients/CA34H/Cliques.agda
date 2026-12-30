{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34H, what computes: a test whether a ledger already tells the exact number of the union, for members of
-- which no four are together. Two members are apart if the ledger says that they share nothing: their high number is 0.
-- If of any four members two are apart, no tuple is in four of them, and then
--
--   the union  =  (all single members + all triples) - all pairs.
--
-- CA33D has this for members in three classes, and the caller gives the classes. Here the caller gives nothing. Members
-- that aren't apart are neighbours, and the test looks for four that are all neighbours of each other. To find them it goes
-- from each member to its earlier neighbours, from there to those that are neighbours of both, and so on. On the way it
-- meets each pair and each triple whose number is needed. Nothing is solved here.

module CA34H.Cliques where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA13D.Arithmetic using (choose)
open import CA13H.Language using (Var)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (everyone)
open import CA30R.Ledger
open import CA30R.Spend using (Question ; pair ; triple)
open import CA32P.Escape using (exactly)
open import CA33D.Classes using (is-zero ; Reading ; reading ; read ; all-singles)

private variable
  A B : Set
  d m n : Nat

------------------------------------------------------------------------
-- 1. Neighbours, and groups of neighbours

-- Members, each with the groups that it belongs to and that have earlier members otherwise. `d` is how large a group is.
Groups : Nat → Set → Set
Groups zero    A = ⊤
Groups (suc d) A = List (A × Groups d A)

-- What a group gives for each of its last members
ends : (A → B) → Groups (suc d) A → List B
ends f []             = []
ends f ((a , _) ∷ gs) = f a ∷ ends f gs

below : (A → Groups d A → List B) → Groups (suc d) A → List B
below f []             = []
below f ((a , g) ∷ gs) = f a g ++ below f gs

-- The members of a family, the newest first
names : Family A m → List A
names {m = zero}  _        = []
names {m = suc m} (as , a) = a ∷ names as

module _ (t : Ledger n) where

  apart : Var n → Var n → Bool
  apart a b = is-zero (high (look t a b))

  -- The earlier ones that aren't apart from this one
  near : Var n → List (Var n) → List (Var n)
  near i []       = []
  near i (m ∷ ms) = choose (apart m i) (near i ms) (m ∷ near i ms)

  -- Those further inside a group are neighbours of all that are further out.
  groups : (d : Nat) → List (Var n) → Groups d (Var n)
  groups zero    _        = tt
  groups (suc d) []       = []
  groups (suc d) (i ∷ ms) = (i , groups d (near i ms)) ∷ groups (suc d) ms

------------------------------------------------------------------------
-- 2. What is needed, and what must not be there

record Four (n : Nat) : Set where
  constructor four
  field
    a b c e : Var n

pairs-in : Groups (suc (suc d)) (Var n) → List (Question n)
pairs-in = below λ i → ends λ m → pair m i

triples-in : Groups (suc (suc (suc d))) (Var n) → List (Question n)
triples-in = below λ i → below λ j → ends λ k → triple k j i

fours-in : Groups 4 (Var n) → List (Four n)
fours-in = below λ i → below λ j → below λ k → ends λ m → four m k j i

------------------------------------------------------------------------
-- 3. The answer

data Verdict (n : Nat) : Set where
  number-is : Nat → Verdict n
  crowded   : Four n → List (Four n) → Verdict n            -- no two of them are known to be apart
  lacking   : Question n → List (Question n) → Verdict n     -- without an exact answer

decided : Nat → List (Four n) → (pairs triples : Reading n) → Verdict n
decided s (f ∷ fs) _                    _                    = crowded f fs
decided s []       (reading p (q ∷ qs)) (reading _ rs)       = lacking q (qs ++ rs)
decided s []       (reading p [])       (reading _ (r ∷ rs)) = lacking r rs
decided s []       (reading p [])       (reading t [])       = number-is ((s + t) - p)

all-groups : Ledger n → Groups 4 (Var n)
all-groups {n} t = groups t 4 (names (everyone n))

verdict : Family Nat n → Ledger n → Verdict n
verdict ns t = from (all-groups t)
  where
  from : Groups 4 (Var _) → Verdict _
  from g = decided (all-singles ns) (fours-in g) (read ns t (pairs-in g)) (read ns t (triples-in g))

-- Limits that were safe stay as they are without a number.
closed-by : Verdict n → Limits → Limits
closed-by (number-is u) k = exactly u
closed-by (crowded _ _) k = k
closed-by (lacking _ _) k = k
