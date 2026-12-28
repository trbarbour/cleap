{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32D, what computes: a smaller upper limit for a union, from what a member shares with
-- any number of earlier ones. Let A₁ … Aₖ come before X. Together they hold at least
--     the sum of X∩Aᵢ, less the sum of X∩Aᵢ∩Aⱼ for i < j
-- of X. So LOW numbers of pairs are added up, and HIGH numbers of triples are taken off again.
-- That is CA29D's lower limit, for the members X∩Aᵢ. Both sums are made before the one is taken
-- from the other: in between, the difference may be below 0.
--   CA31D's best choice of one or two earlier members stays a choice. The larger one counts, and
-- they are never added up. Which earlier members are taken is a parameter.
module CA32D.Many where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; smaller)
open import CA13H.Language using (Var)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each ; everyone)
open import CA30E.Plan using (Plan ; in-order ; parts)
open import CA30R.Ledger
open import CA30R.Spend using (Question ; triple ; State ; state ; left ; ledger ; module Solve)
open import CA31D.Two using (Near ; near ; possible ; discount-of ; module Both)

private variable
  m n : Nat

------------------------------------------------------------------------
-- 1. What many earlier members hold of X

-- How much two earlier members and X have in common, by some estimate
Shared : Nat → Set
Shared n = Near n → Near n → Nat

lows : List (Near n) → Nat
lows []             = 0
lows ((_ , c) ∷ as) = lows as + low c

with-all : Shared n → Near n → List (Near n) → Nat
with-all over a []       = 0
with-all over a (b ∷ bs) = with-all over a bs + over a b

overlaps : Shared n → List (Near n) → Nat
overlaps over []       = 0
overlaps over (a ∷ as) = overlaps over as + with-all over a as

gain : Shared n → List (Near n) → Nat
gain over as = lows as - overlaps over as

------------------------------------------------------------------------
-- 2. Which of them

-- One answer for each member of the list, so none can be taken twice. The answer may depend on
-- all that is known.
Choice : Nat → Set
Choice n = Shared n → List (Near n) → List Bool

kept : {A : Set} → List Bool → List A → List A
kept []           _        = []
kept (_ ∷ _)      []       = []
kept (true ∷ bs)  (a ∷ as) = a ∷ kept bs as
kept (false ∷ bs) (a ∷ as) = kept bs as

all-earlier : Choice n
all-earlier over []       = []
all-earlier over (_ ∷ as) = true ∷ all-earlier over as

-- One after the other, those that bring more than they have in common with the ones taken so far
with-taken : Shared n → List (Near n) → Near n → Nat
with-taken over []       a = 0
with-taken over (b ∷ bs) a = with-taken over bs a + over b a

gaining : Shared n → List (Near n) → List (Near n) → List Bool
gaining over taken []       = []
gaining over taken (a ∷ as) = by (low (snd a) ≤ᵇ with-taken over taken a)
  where
  by : Bool → List Bool
  by true  = false ∷ gaining over taken as
  by false = true ∷ gaining over (a ∷ taken) as

if-gaining : Choice n
if-gaining over = gaining over []

------------------------------------------------------------------------
-- 3. The limit

-- The triples are looked up only if the pairs together are more than the best so far.
with-many : Ledger n → List (Near n) → Nat → Nat
with-many t as best = by (lows as ≤ᵇ best)
  where
  by : Bool → Nat
  by true  = best
  by false = larger best (gain (possible t) as)

module _ (which : Choice n) where

  best-of : Ledger n → List (Near n) → Nat
  best-of t as = with-many t (kept (which (possible t) as) as) (discount-of t as)

  most-shared : Ledger n → Family (Var n) m → Var n → Nat
  most-shared t ps x = best-of t (near t ps x)

  savings-with : Ledger n → Family (Var n) m → Nat
  savings-with {zero}  t _        = 0
  savings-with {suc m} t (ps , x) = savings-with t ps + most-shared t ps x

  upper-with : Family Nat n → Ledger n → Plan 0 n → Nat
  upper-with ns t P = parts ns - savings-with t (in-order P (everyone n))

  -- CA30R's lower limit, and the new upper one, along the same plan
  many-limits : Family Nat n → Ledger n → Plan 0 n → Limits
  many-limits ns t P = from-to (lowest (limits-with ns t P)) (upper-with ns t P)

  ----------------------------------------------------------------------
  -- 4. Triples that are worth a solve. For X the choice is made as if each triple had only what
  -- is certain. If that promises more than what is taken off now, the triples of the choice are
  -- asked for, unless what is certain of one is also the most that is possible.

  module _ (ns : Family Nat n) (t : Ledger n) where

    sure : Var n → Shared n
    sure x a b = certain ns t (fst b) (fst a) x

    module _ (x : Var n) where

      ask-with : Near n → List (Near n) → List (Question n) → List (Question n)
      ask-with a []       qs = qs
      ask-with a (b ∷ bs) qs = choose (sure x a b < possible t a b) (triple (fst b) (fst a) x ∷ ask-with a bs qs) (ask-with a bs qs)

      ask-all : List (Near n) → List (Question n) → List (Question n)
      ask-all []       qs = qs
      ask-all (a ∷ as) qs = ask-with a as (ask-all as qs)

      ask-for : List (Near n) → List (Question n) → List (Question n)
      ask-for as qs = if-more (kept (which (sure x) as) as)
        where
        if-more : List (Near n) → List (Question n)
        if-more cs = choose (gain (sure x) cs ≤ᵇ best-of t as) qs (ask-all cs qs)

    -- The first member of the plan comes first.
    asked-for : Family (Var n) m → List (Question n) → List (Question n)
    asked-for {zero}  _        qs = qs
    asked-for {suc m} (ps , x) qs = asked-for ps (ask-for x (near t ps x) qs)

------------------------------------------------------------------------
-- 5. All of it. CA31D's way comes first, with the whole allowance. What it has left is for the
-- triples of section 4. They don't change a pair, so the plan stays the same.

module Many (which : Choice n) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) where
  open Solve meet number xs ns
  open Both meet number xs ns using (met ; final) renaming (solve to with-two)

  record Outcome : Set where
    constructor outcome
    field
      unspent : Nat         -- what CA31D's way left
      ended   : Run
  open Outcome public

  finish : Run → Run
  finish r@(run-of s k) = by (met k)
    where
    after : Plan 0 n → Limits → State n → Run
    after P k s′ = run-of s′ (narrower k (many-limits which ns (ledger s′) P))
    ask : Plan 0 n → Limits → List (Question n) → Run
    ask P k []       = run-of s k
    ask P k (q ∷ qs) = after P k (spend (q ∷ qs) s)
    more : Plan 0 n → Limits → Bool → Run
    more P k true  = run-of s k
    more P k false = ask P k (asked-for which ns (ledger s) (in-order P (everyone n)) [])
    before : Plan 0 n → Limits → Run
    before P k = more P k (met k)
    with-plan : Plan 0 n → Run
    with-plan P = before P (from-to (lowest k) (smaller (highest k) (upper-with which ns (ledger s) P)))
    by : Bool → Run
    by true  = r
    by false = with-plan (planned (ledger s))

  solve : Nat → Outcome
  solve allowed = from (final (with-two allowed))
    where
    from : Run → Outcome
    from r = outcome (left (reached r)) (finish r)

-- The single members are numbered first.
module Tighter {X : Set} (meet : X → X → X) (number : X → Nat) where

  tighter : Choice n → Nat → Family X n → Limits
  tighter which allowed xs = from (each number xs)
    where
    from : Family Nat _ → Limits
    from ns = Solve.Run.known (Many.Outcome.ended (Many.solve which meet number xs ns allowed))

module Blocks {j : Nat} where
  open Tighter {Block j} joint tuples public

  -- With all earlier members, and with those that gain
  with-everyone with-gaining : Nat → Family (Block j) n → Limits
  with-everyone = tighter all-earlier
  with-gaining  = tighter if-gaining
