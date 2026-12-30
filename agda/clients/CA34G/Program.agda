{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34G, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The verified core
-- doesn't import it. A request is a letter and then the numbers of CA33G's requests: positions, blocks, each block with a parent, which
-- isn't used here, the number of terms, and the terms. All ways read one table of joint masses.
--   s    the lower and the upper limit with the shared forest
--   o    with a forest for each term's own numbers
--   b    with the better one of the two for each term, in each direction
--   c    the lower limit of `s` and the upper one of `o`, for which no further block is solved
--   u    only the upper limit of `s`, and v only the one of `o`: no triple is read
--   h    1 if no term has a heavier forest than its own, by CA30E's test, or else 0
--   p    the shared plan and then each term's own plan: for each member, the last one first, its name, 0 for the newest block,
--        and its parent, 0 for none and k for the k-th member before it
--   e    the mass of the union, from a list of its tuples
module CA34G.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA13H.Language using (Var)
open import CA14C.Project using (size)
open import CA23F.Program using (numbers)
open import CA27F.Union using (Block)
open import CA29D.Forest using (Family ; Forest)
open import CA30E.Grow using (plan ; everyone)
open import CA30E.Plan using (Plan ; in-order ; forest-of)
open import CA31G.Program using (shown-numbers)
open import CA33G.Program using (request ; listed-union)
open import CA33G.Sum using (Terms)
open import CA34G.Forests renaming (numbers to numbers-by)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList)

private variable
  j m n : Nat

place : Var n → Nat
place {n = suc n} (inl _) = 0
place {n = suc n} (inr i) = suc (place i)

plan-numbers : Plan 0 n → List Nat → List Nat
plan-numbers {n} P = go (forest-of P) (in-order P (everyone n))
  where
  go : {m : Nat} → Forest m → Family (Var n) m → List Nat → List Nat
  go {zero}  _             _        ks = ks
  go {suc m} (F , nothing) (ps , p) ks = place p ∷ 0 ∷ go F ps ks
  go {suc m} (F , just i)  (ps , p) ks = place p ∷ suc (place i) ∷ go F ps ks

plans : Nat → Table (List Nat) n → List Nat
plans {n} k t = plan-numbers (shared-plan t) (go k (λ ks → ks))
  where
  go : Nat → (List Nat → List Nat) → List Nat
  go zero    from = []
  go (suc k) from = plan-numbers (plan (grown-for (read (λ ks → first (from ks)) t))) (go k (λ ks → rest (from ks)))

both-of highest-of : Limits → String
both-of l    = shown-numbers (lowest l ∷ highest l ∷ [])
highest-of l = shown-numbers (highest l ∷ [])

by-way : (Limits → String) → Way → List Nat → String
by-way f way = request λ j n _ as Ps → f (limits-by way Ps as)

served : Char → List Nat → String
served 's' = by-way both-of shared
served 'o' = by-way both-of separate
served 'b' = by-way both-of both
served 'c' = by-way both-of cheap
served 'u' = by-way highest-of shared
served 'v' = by-way highest-of separate
served 'h' = request λ j n _ as Ps → shown-numbers (answer (tested (length Ps) (λ ks → ks) (known Ps as)) ∷ [])
  where
  answer : Bool → Nat
  answer true  = 1
  answer false = 0
served 'p' = request λ j n _ as Ps → shown-numbers (plans (length Ps) (known Ps as))
served 'e' = request λ j n _ as Ps → shown-numbers (listed-union Ps as ∷ [])
served _   = λ _ → "not a request\n"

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
