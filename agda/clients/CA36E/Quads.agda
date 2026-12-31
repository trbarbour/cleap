{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36E, what computes: the number of a union although some tuples are in four members. CA35D stops at four members of which
-- each three share something. Here the number of what such four share is read too. Then
--
--   the union  =  (all single members + all triples) - (all pairs + all fours)
--
-- unless a tuple is in five members. Of each five members, some four must share nothing, or else the five are named.
-- Fours of which three share nothing count as zero, and only for that reason. All others need an exact answer. Without
-- it they are lacking. Then the formula with a high number in its place is still a safe lower limit, and so it is if five are named.
-- The answers for fours stand in a list of their own, since a ledger holds pairs and triples only. Nothing is solved in the test.
module CA36E.Quads where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA13D.Arithmetic using (choose ; smaller)
open import CA13H.Language using (Var)
open import CA27F.Union using (Block ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (everyone)
open import CA30R.Ledger using (Ledger ; Limits ; from-to ; lowest ; highest ; larger)
open import CA30R.Spend using (Question ; triple)
open import CA32P.Escape using (known ; exactly)
open import CA33D.Classes using (is-zero ; Reading ; reading ; amount ; missing ; read ; all-singles)
open import CA34H.Cliques using (names ; groups)
open import CA35D.Triples public using (Four ; four ; Groups ; below ; those ; some-in ; pairs-in ; triples-in ; all-groups ; uncovered-in)
open import CA35R.Quadruples public using (same-four ; together)

private variable
  j n : Nat

------------------------------------------------------------------------
-- 1. Answers for fours. The order of the members counts, and the first entry.

Answers : Nat → Set
Answers n = List (Four n × Nat)

answer-to : Answers n → Four n → Maybe Nat
answer-to []             f = nothing
answer-to ((g , v) ∷ st) f = choose (same-four f g) (just v) (answer-to st f)

not-none : Maybe Nat → Bool
not-none nothing  = false
not-none (just v) = choose (is-zero v) false true

-- Is it known that these four share something?
shared-by : Answers n → Four n → Bool
shared-by st f = not-none (answer-to st f)

-- For blocks: these fours solved, and nothing kept of the solutions but their number
solve-all : Family (Block j) n → List (Four n) → Answers n
solve-all as []       = []
solve-all as (f ∷ fs) = (f , tuples (together as f)) ∷ solve-all as fs

------------------------------------------------------------------------
-- 2. The sum of the fours

-- `total` is exact if nothing is missing, and otherwise too high.
record Sum₄ (n : Nat) : Set where
  constructor sum₄
  field
    total  : Nat
    others : List (Four n)
open Sum₄ public

module _ (ns : Family Nat n) (t : Ledger n) (st : Answers n) where

  -- Four share at most what any three of them do.
  least : Four n → Nat
  least (four a b c e) = smaller (smaller (known ns t (triple a b c)) (known ns t (triple a b e))) (smaller (known ns t (triple a c e)) (known ns t (triple b c e)))

  one-more : Four n → Sum₄ n → Maybe Nat → Sum₄ n
  one-more f (sum₄ v fs) (just w) = sum₄ (v + w) fs
  one-more f (sum₄ v fs) nothing  = sum₄ (v + least f) (f ∷ fs)

  add-up : List (Four n) → Sum₄ n
  add-up []       = sum₄ 0 []
  add-up (f ∷ fs) = one-more f (add-up fs) (answer-to st f)

------------------------------------------------------------------------
-- 3. Five of which each four share something

record Five (n : Nat) : Set where
  constructor five
  field
    a b c e o : Var n

module _ (ns : Family Nat n) (t : Ledger n) (st : Answers n) where

  -- The four fours of these five that have this first member
  with-fifth : (m k j i l : Var n) → Bool
  with-fifth m k j i l = choose (shared-by st (four l k j i)) (choose (shared-by st (four l m j i)) (choose (shared-by st (four l m k i)) (shared-by st (four l m k j)) false) false) false

  -- With the newest members i, j and k, then m, and the fifth one last
  from-m : (k j i m : Var n) → Groups 1 (Var n) → List (Five n)
  from-m k j i m ls = choose (shared-by st (four m k j i)) (those (with-fifth m k j i) (λ l → five l m k j i) ls) []

  from-k : (j i k : Var n) → Groups 2 (Var n) → List (Five n)
  from-k j i k ms = choose (some-in ns t (triple k j i)) (below (from-m k j i) ms) []

  from-j : (i j : Var n) → Groups 3 (Var n) → List (Five n)
  from-j i j = below (from-k j i)

  from-i : (i : Var n) → Groups 4 (Var n) → List (Five n)
  from-i i = below (from-j i)

  fives-in : Groups 5 (Var n) → List (Five n)
  fives-in = below from-i

------------------------------------------------------------------------
-- 4. The answer

data Verdict (n : Nat) : Set where
  number-is  : Nat → Verdict n
  five-share : Five n → List (Five n) → Verdict n            -- each four of them share something
  lacking    : Question n → List (Question n) → Verdict n     -- pairs and triples without an exact answer
  lacking₄   : Four n → List (Four n) → Verdict n             -- all pairs and triples have one, but not these fours

all-fives : Family Nat n → Ledger n → Answers n → List (Five n)
all-fives {n} ns t st = fives-in ns t st (groups t 5 (names (everyone n)))

-- `s` is the sum of the single members.
decided : Nat → List (Five n) → (pairs triples : Reading n) → Sum₄ n → Verdict n
decided s (f ∷ fs) _                    _                    _                  = five-share f fs
decided s []       (reading p (q ∷ qs)) (reading _ rs)       _                  = lacking q (qs ++ rs)
decided s []       (reading p [])       (reading _ (r ∷ rs)) _                  = lacking r rs
decided s []       (reading p [])       (reading _ [])       (sum₄ _ (f ∷ fs)) = lacking₄ f fs
decided s []       (reading p [])       (reading r [])       (sum₄ q [])       = number-is ((s + r) - (p + q))

-- Without a candidate for four there is none for five.
needed-fives : List (Four n) → List (Five n) → List (Five n)
needed-fives []      _  = []
needed-fives (_ ∷ _) fs = fs

verdict : Family Nat n → Ledger n → Answers n → Verdict n
verdict ns t st = from (all-groups t)
  where
  from : Groups 4 (Var _) → Verdict _
  from g = with-fours (uncovered-in ns t g)
    where
    with-fours : List (Four _) → Verdict _
    with-fours fs = decided (all-singles ns) (needed-fives fs (all-fives ns t st)) (read ns t (pairs-in g)) (read ns t (triples-in g)) (add-up ns t st fs)

-- A lower limit that needs no exact fours, and holds whatever five share. It is 0 without all pairs and triples.
lower : Nat → (pairs triples : Reading n) → Nat → Nat
lower s (reading p [])      (reading r [])      q = (s + r) - (p + q)
lower s (reading _ [])      (reading _ (_ ∷ _)) _ = 0
lower s (reading _ (_ ∷ _)) _                   _ = 0

at-least : Family Nat n → Ledger n → Answers n → Nat
at-least ns t st = from (all-groups t)
  where
  from : Groups 4 (Var _) → Nat
  from g = lower (all-singles ns) (read ns t (pairs-in g)) (read ns t (triples-in g)) (total (add-up ns t st (uncovered-in ns t g)))

-- What safe limits become
closed-by : Verdict n → Nat → Limits → Limits
closed-by (number-is u) _ k = exactly u
closed-by _             l k = from-to (larger (lowest k) l) (highest k)
