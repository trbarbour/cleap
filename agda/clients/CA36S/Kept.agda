{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36S, what computes, first part: CA36D's limits by region, kept while the answers come in. The members are in parts. Each part has
-- its members in the order of the names, and the sum of the limits of its regions. Two members of two parts are apart by the ledger.
-- An answer changes only the parts that have all members of the question. If a pair turns out to be empty, its part is cut into its regions.
-- All other parts stay, with their numbers.
--   A number is worked out when somebody looks at it, and then at most once. Before a part is cut, the ledger is asked again whether
-- the pieces are apart. If they weren't, the part would stay as it is, which is right too. So no piece depends on how they were found.

module CA36S.Kept where

open import Kics.Base
open import CA13D.Arithmetic using (choose)
open import CA13H.Language using (Var)
open import CA15C.Finite using (size)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (everyone ; same)
open import CA30R.Ledger using (Ledger ; Limits ; from-to)
open import CA30R.Spend using (Question ; pair ; triple)
open import CA32D.Many using (Choice)
open import CA34H.Cliques using (apart ; names)
open import CA36D.Regions using (regions-of ; from-all ; plus ; all-in)

private variable
  A : Set
  n : Nat

------------------------------------------------------------------------
-- 1. Members in two lists

is-in : List (Var n) → Var n → Bool
is-in []       a = false
is-in (m ∷ ms) a = choose (same a m) true (is-in ms a)

those : (A → Bool) → List A → List A
those p []       = []
those p (x ∷ xs) = choose (p x) (x ∷ those p xs) (those p xs)

not-those : (A → Bool) → List A → List A
not-those p []       = []
not-those p (x ∷ xs) = choose (p x) (not-those p xs) (x ∷ not-those p xs)

module _ (t : Ledger n) where

  -- Is each of those apart from each of the others? As in CA36D a newer member is asked against the older ones.
  can-part : (Var n → Bool) → List (Var n) → Bool
  can-part p []       = true
  can-part p (i ∷ ms) = choose (from-all t i (choose (p i) (not-those p ms) (those p ms))) (can-part p ms) false

------------------------------------------------------------------------
-- 2. The parts

-- How many regions, and the sum of their limits
Tally : Set
Tally = Nat × Limits

none-yet : Tally
none-yet = 0 , from-to 0 0

both : Tally → Tally → Tally
both (a , k) (b , l) = a + b , plus k l

-- A data type, so that a match on it isn't worked out once for each field (as `Grown` in CA36D)
data Part (n : Nat) : Set where
  held : List (Var n) → Tally → Part n

-- Does the list have all members of a question?
has-all : List (Var n) → Question n → Bool
has-all ms (pair a b)     = choose (is-in ms a) (is-in ms b) false
has-all ms (triple a b c) = choose (is-in ms a) (choose (is-in ms b) (is-in ms c) false) false

module _ (which : {m : Nat} → Choice m) (ns : Family Nat n) where

  tally : Ledger n → List (Var n) → Tally
  tally t ms = by (regions-of t ms)
    where
    by : List (List (Var n)) → Tally
    by gs = size gs , all-in which ns t gs

  part-of : Ledger n → List (Var n) → Part n
  part-of t ms = held ms (tally t ms)

  -- These members in these regions, one part for each
  cut-into : Ledger n → List (List (Var n)) → List (Var n) → List (Part n)
  cut-into t (g ∷ h ∷ gs) ms = choose (can-part t (is-in g) ms) (part-of t (those (is-in g) ms) ∷ cut-into t (h ∷ gs) (not-those (is-in g) ms)) (part-of t ms ∷ [])
  cut-into t _            ms = part-of t ms ∷ []

  split : Ledger n → List (Var n) → List (Part n)
  split t ms = cut-into t (regions-of t ms) ms

  all-parts : Ledger n → List (Part n)
  all-parts t = split t (names (everyone n))

  ----------------------------------------------------------------------
  -- 3. One answer

  -- What was open to `t` has its answer in `u`. Only an empty pair can cut a part.
  again : (u : Ledger n) → Question n → List (Var n) → List (Part n)
  again u (pair a b)     ms = choose (apart u a b) (split u ms) (part-of u ms ∷ [])
  again u (triple _ _ _) ms = part-of u ms ∷ []

  renew : (u : Ledger n) → Question n → List (Part n) → List (Part n)
  renew u q []              = []
  renew u q (held ms k ∷ ps) = choose (has-all ms q) (again u q ms ++ renew u q ps) (held ms k ∷ renew u q ps)

  -- A pair that was apart already isn't worth a question. If it is answered all the same, its members may be in two parts, and we begin again.
  answered : (t u : Ledger n) → Question n → List (Part n) → List (Part n)
  answered t u q@(pair a b)     ps = choose (choose (apart t a b) true (apart t b a)) (all-parts u) (renew u q ps)
  answered t u q@(triple _ _ _) ps = renew u q ps

-- The sum of the parts
total : List (Part n) → Tally
total []              = none-yet
total (held _ k ∷ ps) = both k (total ps)
