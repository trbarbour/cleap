{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31F, what computes: a solved pair says something of other pairs. If x lies in y, then
-- what x shares with a third member, y shares too. So for each z
--   the low number of y and z is at least that of x and z, and
--   the high number of x and z is at most that of y and z.
-- Nothing goes the other way. A pair that shares nothing is a high number of 0, and goes down
-- to every x in y by the same rule. That x lies in y is read off the ledger: its low number for
-- them is x's own number.
--   Then CA30R's rounds, with a sweep after each solved pair.
module CA31F.Sweep where

open import Kics.Base
open import Agda.Builtin.Nat using (_<_)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; smaller)
open import CA13H.Language using (Var)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family ; at)
open import CA30E.Grow using (each ; named)
open import CA30R.Ledger
open import CA30R.Spend using (Question ; pair ; triple ; open-question ; star ; others ; along-plan ; State ; state ; left ; ledger ; module Solve)

private variable
  n : Nat

------------------------------------------------------------------------
-- 1. One member in another one

lies-in : Family Nat n → Ledger n → Var n → Var n → Bool
lies-in ns t x y = at ns x ≤ᵇ low (look t x y)

raised lowered : Cell n → Cell n → Cell n
raised  from c = cell (larger (low from) (low c)) (high c) (thirds c)
lowered from c = cell (low c) (smaller (high from) (high c)) (thirds c)

together : {X Y Z : Set} → (X → Y → Z) → Family X n → Family Y n → Family Z n
together {n = zero}  f _        _        = tt
together {n = suc n} f (xs , x) (ys , y) = together f xs ys , f x y

-- In a row there are the cells of one member with all of them.
within-row : Var n → Var n → Family (Cell n) n → Family (Cell n) n
within-row x y row = change (lowered (at row y)) (change (raised (at row x)) row y) x

-- x lies in y: both rules, for every third member and in both directions of the ledger
passed-on : Var n → Var n → Ledger n → Ledger n
passed-on x y t = by (each (within-row x y) t)
  where
  by : Ledger _ → Ledger _
  by t = change (together lowered (at t y)) (change (together raised (at t x)) t y) x

-- Does it tell anything new?
news : Cell n → Cell n → Bool
news c c′ = choose (low c′ < low c) true (high c′ < high c)

some : Family Bool n → Bool
some {zero}  _        = false
some {suc m} (bs , b) = choose b true (some bs)

tells : Family (Cell n) n → Family (Cell n) n → Bool
tells row-x row-y = some (together news row-x row-y)

useful : Family Nat n → Ledger n → Var n → Var n → Bool
useful ns t x y = choose (lies-in ns t x y) (tells (at t x) (at t y)) false

try : Family Nat n → Var n × Var n → Ledger n → Ledger n
try ns (x , y) t = choose (useful ns t x y) (passed-on x y t) t

------------------------------------------------------------------------
-- 2. Sweeps. Each is a list of such tries, so it ends.

tries : Family Nat n → List (Var n × Var n) → Ledger n → Ledger n
tries ns []       t = t
tries ns (e ∷ es) t = tries ns es (try ns e t)

-- After a pair was solved: these two, and each of them with every other one
near : {n : Nat} → Var n → Var n → List (Var n × Var n)
near {n} a b = (a , b) ∷ (b , a) ∷ with-all (named n)
  where
  with-all : List (Var n) → List (Var n × Var n)
  with-all []       = []
  with-all (z ∷ zs) = (a , z) ∷ (z , a) ∷ (b , z) ∷ (z , b) ∷ with-all zs

with-each : Var n → List (Var n) → List (Var n × Var n) → List (Var n × Var n)
with-each x []       es = es
with-each x (y ∷ ys) es = (x , y) ∷ with-each x ys es

each-with : List (Var n) → List (Var n) → List (Var n × Var n)
each-with []       ys = []
each-with (x ∷ xs) ys = with-each x ys (each-with xs ys)

everywhere : (n : Nat) → List (Var n × Var n)
everywhere n = each-with (named n) (named n)

-- Is there nothing left to do for these?
calm : Family Nat n → List (Var n × Var n) → Ledger n → Bool
calm ns []             t = true
calm ns ((x , y) ∷ es) t = choose (useful ns t x y) false (calm ns es t)

-- Over all pairs, until nothing is left to do, and at most so many times
until-calm : Nat → Family Nat n → Ledger n → Ledger n
until-calm         zero    ns t = t
until-calm {n} (suc k) ns t = choose (calm ns (everywhere n) t) t (until-calm k ns (tries ns (everywhere n) t))

------------------------------------------------------------------------
-- 3. The rounds of CA30R. The rule for what is done after a pair is a parameter.

data Rule : Set where
  no-sweep near-sweep : Rule
  full-sweep          : Nat → Rule

swept : Rule → Family Nat n → Var n → Var n → Ledger n → Ledger n
swept no-sweep       ns a b t = t
swept near-sweep     ns a b t = tries ns (near a b) t
swept (full-sweep k) ns a b t = until-calm k ns t

module Swept {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (rule : Rule) where

  open Solve meet number xs ns using (solved ; Run ; run-of ; reached ; known ; narrower ; begin)

  answered : Ledger n → Question n → Ledger n
  answered t q@(pair a b)     = swept rule ns a b (solved t q)
  answered t q@(triple _ _ _) = solved t q

  spend : List (Question n) → State n → State n
  spend []       s                 = s
  spend (q ∷ qs) s@(state zero t)  = s
  spend (q ∷ qs) (state (suc k) t) = choose (open-question ns t q) (spend qs (state k (answered t q))) (spend qs (state (suc k) t))

  round : (Family Nat n → Ledger n → List (Question n)) → Run → Run
  round questions r@(run-of (state zero _) _)      = r
  round questions r@(run-of s@(state (suc _) t) k) = choose (highest k ≤ᵇ lowest k) r (after (spend (questions ns t) s))
    where
    after : State n → Run
    after s = run-of s (narrower k (limits ns (ledger s)))

  run : Nat → Run
  run allowed = round along-plan (round others (round star (begin allowed)))

module Blocks {j : Nat} {n : Nat} (rule : Rule) (allowed : Nat) (as : Family (Block j) n) where

  bounded : Limits
  bounded = from (each tuples as)
    where
    from : Family Nat n → Limits
    from ns = Solve.Run.known (Swept.run joint tuples as ns rule allowed)
