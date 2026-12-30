{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35G, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The verified core
-- doesn't import it. A request is a letter and then the numbers of CA34G.Program's requests. The letters of that program mean the same here.
--   t    how many triples have to be done for the whole shared lower limit, how many the agenda has, the upper limit, 1 if CA30E's test certifies
--        it and else 0, and then the lower limit before the first triple and after each one
--   n    the agenda: for each triple the names of its members, 0 for the newest block, and how often the shared forest and each term's own ask for it
--   B    a budget comes before the numbers. The whole shared lower limit, and then so many triples more: both limits, the triples solved, and those
--        that are left. Each step is worked out before the next one.
--   L    the same, but nothing is worked out before the end
--   0    only the beginning: both limits before any triple, and how many triples the agenda has
module CA35G.Program where

open import Kics.Base
open import Agda.Builtin.Strict using (primForce)
open import CA12D.Program using (lines)
open import CA14C.Project using (size)
open import CA23F.Program using (numbers ; one)
open import CA13H.Language using (Var)
open import CA27F.Union using (Block)
open import CA29D.Forest using (Family)
open import CA31G.Program using (shown-numbers)
open import CA33G.Program using (request)
open import CA33G.Sum using (Terms)
open import CA34G.Forests using (length ; first ; rest ; lowest ; highest ; Limits ; tested ; known)
open import CA34G.Program using (place) renaming (served to served-before)
open import CA35G.Refining
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList)

private variable
  j n : Nat

------------------------------------------------------------------------
-- 1. Steps that are worked out

row-size : Row → Nat
row-size (row o t s w u) = primForce o λ _ → primForce t λ _ → primForce s λ _ → primForce w λ _ → primForce u λ _ → 0

rows-size : List Row → Nat
rows-size []       = 0
rows-size (r ∷ rs) = primForce (row-size r) λ _ → rows-size rs

uses-size : List Nat → Nat
uses-size []       = 0
uses-size (u ∷ us) = primForce u λ _ → uses-size us

items-size : List (Item n) → Nat
items-size []                              = 0
items-size (item (three-of a b c) us ∷ is) = primForce (place a + (place b + place c)) λ _ → primForce (uses-size us) λ _ → primForce (items-size is) suc

evened : State n → State n
evened S = primForce (rows-size (rows S)) λ _ → primForce (spent S) λ _ → S

-- Equal to `refine` (`SPLIT` and `primForceLemma`). It stops when nothing is left to do, as `refine` does
stepped   : (Three n → List Nat) → Nat → State n → State n
step-from : (Three n → List Nat) → List (Item n) → Nat → State n → State n
stepped value zero    S = S
stepped value (suc g) S = step-from value (ahead S) g S
step-from value []      g S = S
step-from value (_ ∷ _) g S = primForce (evened (refine value 1 S)) λ S → stepped value g S

ready : Terms j → Family (Block j) n → State n
ready Ps as = by (begun Ps as)
  where
  by : State _ → State _
  by S = primForce (rows-size (rows S)) λ _ → primForce (items-size (ahead S)) λ _ → S

------------------------------------------------------------------------
-- 2. What is printed

lows : (Three n → List Nat) → Nat → State n → List Nat
lows value zero    S = lowest (now (rows S)) ∷ []
lows value (suc g) S = lowest (now (rows S)) ∷ lows value g (evened (refine value 1 S))

flag : Bool → Nat
flag true  = 1
flag false = 0

traced : Terms j → Family (Block j) n → List Nat
traced Ps as = by (ready Ps as)
  where
  by : State _ → List Nat
  by S = until-first (ahead S) ∷ size (ahead S) ∷ highest (now (rows S)) ∷ flag (tested (length Ps) (λ ks → ks) (known Ps as)) ∷ lows (mass-of Ps as) (size (ahead S)) S

named : Nat → List (Item n) → List Nat
named k []                              = []
named k (item (three-of a b c) us ∷ is) = place a ∷ place b ∷ place c ∷ padded k us (named k is)
  where
  padded : Nat → List Nat → List Nat → List Nat
  padded zero    us ks = ks
  padded (suc k) us ks = first us ∷ padded k (rest us) ks

ended : State n → List Nat
ended S = by (now (rows S))
  where
  by : Limits → List Nat
  by l = lowest l ∷ highest l ∷ spent S ∷ size (ahead S) ∷ []

budgeted : Bool → Nat → Terms j → Family (Block j) n → List Nat
budgeted true g Ps as = by (ready Ps as)
  where
  by : State _ → List Nat
  by S = primForce (until-first (ahead S)) λ f → ended (stepped (mass-of Ps as) g (stepped (mass-of Ps as) f S))
budgeted false g Ps as = ended (refine (mass-of Ps as) g (opened Ps as))

with-budget : Bool → List Nat → String
with-budget b ns = by (one ns)
  where
  by : Maybe (Nat × List Nat) → String
  by nothing         = "not a request\n"
  by (just (g , ns)) = request (λ j n _ as Ps → shown-numbers (budgeted b g Ps as)) ns

served : Char → List Nat → String
served 't' = request λ j n _ as Ps → shown-numbers (traced Ps as)
served 'n' = request λ j n _ as Ps → shown-numbers (named (suc (length Ps)) (ahead (begun Ps as)))
served '0' = request λ j n _ as Ps → shown-numbers (ended (ready Ps as))
served 'B' = with-budget true
served 'L' = with-budget false
served e   = served-before e

line : List Char → String
line []       = ""
line (e ∷ cs) = by (numbers (suc (size cs)) cs)
  where
  by : Maybe (List Nat) → String
  by nothing   = "not a request\n"
  by (just ns) = served e ns

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []       = ""
  each (l ∷ ls) = line l & each ls
    where open import Asking using (_&_)
