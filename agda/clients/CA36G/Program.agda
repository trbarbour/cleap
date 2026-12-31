{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36G, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The verified core doesn't import it. A request is a
-- letter and then the numbers of CA34G.Program's requests. The letters of CA35G.Program mean the same here. New ones, each for the sparse agenda what
-- another letter is for CA35G's:
--   s    as t: the triples for the shared lower limit, all triples, the upper limit, 1 if CA30E's test certifies it and else 0, and then the lower limit
--        before the first triple and after each one
--   m    as n: the agenda
--   S    as B: a budget comes before the numbers. The whole shared lower limit, and then so many triples more
--   a    as 0: only the beginning, and how many triples the agenda has
--   k    what comes before either agenda, and neither of them: the limits before any triple, and twice the number of blocks, from the shared forest
module CA36G.Program where

open import Kics.Base
open import Agda.Builtin.Strict using (primForce)
open import CA12D.Program using (lines)
open import CA14C.Project using (size)
open import CA23F.Program using (numbers ; one)
open import CA27F.Union using (Block)
open import CA29D.Forest using (Family)
open import CA31G.Program using (shown-numbers)
open import CA33G.Program using (request)
open import CA33G.Sum using (Terms)
open import CA30E.Plan using (Plan)
open import CA34G.Forests using (length ; lowest ; highest ; tested ; known ; Table ; shared-plan)
open import CA34G.Program using (plan-numbers)
open import CA35G.Program using (rows-size ; items-size ; stepped ; lows ; flag ; named ; ended) renaming (served to served-before)
open import CA35G.Refining
open import CA36G.Sparse
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList)

private variable
  j n : Nat

ready : Terms j → Family (Block j) n → State n
ready Ps as = by (started Ps as)
  where
  by : State _ → State _
  by S = primForce (rows-size (rows S)) λ _ → primForce (items-size (ahead S)) λ _ → S

traced : Terms j → Family (Block j) n → List Nat
traced Ps as = by (ready Ps as)
  where
  by : State _ → List Nat
  by S = until-first (ahead S) ∷ size (ahead S) ∷ highest (now (rows S)) ∷ flag (tested (length Ps) (λ ks → ks) (known Ps as)) ∷ lows (mass-of Ps as) (size (ahead S)) S

without-agenda : Nat → Table (List Nat) n → List Nat
without-agenda k t = by (own-plans k (λ ks → ks) t)
  where
  by : List (Plan 0 _) → List Nat
  by Ps = also (now (first-rows Ps (λ ks → ks) t))
    where
    also : _ → List Nat
    also l = lowest l ∷ highest l ∷ size (plan-numbers (shared-plan t) []) ∷ []

budgeted : Nat → Terms j → Family (Block j) n → List Nat
budgeted g Ps as = by (ready Ps as)
  where
  by : State _ → List Nat
  by S = primForce (until-first (ahead S)) λ f → ended (stepped (mass-of Ps as) g (stepped (mass-of Ps as) f S))

with-budget : List Nat → String
with-budget ns = by (one ns)
  where
  by : Maybe (Nat × List Nat) → String
  by nothing         = "not a request\n"
  by (just (g , ns)) = request (λ j n _ as Ps → shown-numbers (budgeted g Ps as)) ns

served : Char → List Nat → String
served 's' = request λ j n _ as Ps → shown-numbers (traced Ps as)
served 'm' = request λ j n _ as Ps → shown-numbers (named (suc (length Ps)) (ahead (started Ps as)))
served 'a' = request λ j n _ as Ps → shown-numbers (ended (ready Ps as))
served 'k' = request λ j n _ as Ps → shown-numbers (without-agenda (length Ps) (known Ps as))
served 'S' = with-budget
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
  open import Asking using (_&_)
  each : List (List Char) → String
  each []       = ""
  each (l ∷ ls) = line l & each ls
