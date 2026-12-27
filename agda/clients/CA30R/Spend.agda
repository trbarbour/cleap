{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30R, what computes, second part: a fixed number of solves is spent. A question is a
-- pair or a triple. One whose answer can't change a limit is passed over, and costs nothing.
-- The questions come in three rounds: the largest member with each other one, the other pairs,
-- those with the highest numbers first, and then the triples of the plan. Between the rounds
-- the limits are compared. If they meet, the number is known, and nothing more is solved.
module CA30R.Spend where

open import Kics.Base
open import Agda.Builtin.Nat using (_<_)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; smaller)
open import CA13H.Language using (Var)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family ; Forest ; at)
open import CA30E.Grow using (Edge ; one ; other ; each ; everyone ; between ; named ; same)
open import CA30E.Plan using (forest-of ; in-order)
open import CA30R.Ledger

private variable
  m n : Nat

data Question (n : Nat) : Set where
  pair   : Var n → Var n → Question n
  triple : (a b c : Var n) → Question n

-- Can the answer tell more than is known?
open-question : Family Nat n → Ledger n → Question n → Bool
open-question ns t (pair a b)     = low (look t a b) < high (look t a b)
open-question ns t (triple a b c) = certain ns t a b c < smaller (high (look t a b)) (smaller (high (look t b c)) (high (look t a c)))

------------------------------------------------------------------------
-- The rounds

pairs-of : List (Edge n) → List (Question n)
pairs-of []       = []
pairs-of (e ∷ es) = pair (one e) (other e) ∷ pairs-of es

largest-name : Family Nat (suc n) → Var (suc n)
largest-name {zero}  _        = inl tt
largest-name {suc n} (ns , x) = by (largest-name ns)
  where
  by : Var (suc n) → Var (suc (suc n))
  by i = choose (x < at ns i) (inr i) (inl tt)

star : Family Nat n → Ledger n → List (Question n)
star {zero}  ns t = []
star {suc n} ns t = with-all (named (suc n))
  where
  c = largest-name ns
  with-all : List (Var (suc n)) → List (Question (suc n))
  with-all []       = []
  with-all (a ∷ as) = choose (same c a) (with-all as) (pair c a ∷ with-all as)

others : Family Nat n → Ledger n → List (Question n)
others {n} ns t = pairs-of (between (λ a b → high (look t a b)) (named n))

along-plan : Family Nat n → Ledger n → List (Question n)
along-plan {n} ns t = all (forest-of (planned t)) (in-order (planned t) (everyone n))
  where
  edges-with : {m : Nat} → Forest m → Family (Var n) m → Var n → List (Question n) → List (Question n)
  edges-with {zero}  _             _        c qs = qs
  edges-with {suc m} (F , nothing) (ps , b) c qs = edges-with F ps c qs
  edges-with {suc m} (F , just i)  (ps , b) c qs = edges-with F ps c (triple (at ps i) b c ∷ qs)
  all : {m : Nat} → Forest m → Family (Var n) m → List (Question n)
  all {zero}  _       _        = []
  all {suc m} (F , _) (ps , c) = edges-with F ps c (all F ps)

------------------------------------------------------------------------
-- Spending

record State (n : Nat) : Set where
  constructor state
  field
    left   : Nat            -- how many may still be solved
    ledger : Ledger n
open State public

module Solve {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) where

  solved : Ledger n → Question n → Ledger n
  solved t (pair a b)     = pair-solved t a b (number (meet (at xs a) (at xs b)))
  solved t (triple a b c) = triple-solved t a b c (number (meet (meet (at xs a) (at xs b)) (at xs c)))

  spend : List (Question n) → State n → State n
  spend []       s                  = s
  spend (q ∷ qs) s@(state zero t)    = s
  spend (q ∷ qs) (state (suc k) t) = by (open-question ns t q)
    where
    by : Bool → State n
    by true  = spend qs (state k (solved t q))
    by false = spend qs (state (suc k) t)

  record Run : Set where
    constructor run-of
    field
      reached : State n
      known   : Limits
  open Run public

  narrower : Limits → Limits → Limits
  narrower (from-to l h) (from-to l′ h′) = from-to (larger l l′) (smaller h h′)

  round : (Family Nat n → Ledger n → List (Question n)) → Run → Run
  round questions r@(run-of (state zero _) _)      = r
  round questions r@(run-of s@(state (suc _) t) k) = by (highest k ≤ᵇ lowest k)
    where
    after : State n → Run
    after s′ = run-of s′ (narrower k (limits ns (ledger s′)))
    by : Bool → Run
    by true  = r
    by false = after (spend (questions ns t) s)

  begin : Nat → Run
  begin allowed = run-of (state allowed (fresh ns)) (limits ns (fresh ns))

  run : Nat → Run
  run allowed = round along-plan (round others (round star (begin allowed)))

-- The single members are numbered first.
module Bounded {X : Set} (meet : X → X → X) (number : X → Nat) where

  bounded : {n : Nat} → Nat → Family X n → Limits
  bounded {n} allowed xs = from (each number xs)
    where
    from : Family Nat n → Limits
    from ns = Solve.Run.known (Solve.run meet number xs ns allowed)

module Blocks {j : Nat} = Bounded {Block j} joint tuples
