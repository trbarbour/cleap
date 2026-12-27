{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29F, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   w    the weight of the tuple, by one product
--   s    its two factors: of the classes that are seen, and of the hidden ones
--   l    the weight of the tuple, as the sum over CA27E's extensions
--   b    the same as the sum over all rows of the store that show the tuple
--   a    the weight of all rows, by one product
--   x    wrong on purpose: as w, without asking whether a coordinate is negated
-- The numbers: how many names, for each name its weight for false and for true, and then a request
-- as CA27E.Program reads it. The names are counted from the newest, which is 0.
module CA29F.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA13H.Enumerate using (listed)
open import CA13H.Language using (Val)
open import CA13H.Store using (Store ; solve)
open import CA18H.Lists using (total)
open import CA21J.Tuples using (Selection ; picked)
open import CA23F.Program using (Reader ; one ; several ; numbers ; _>>=_)
open import CA24K.Classes using (as-row)
open import CA27E.Exact using (weight-of)
open import CA27E.Program using (Request ; request ; same-tuple ; unsigned) renaming (whole to CA27E-request)
open import CA29F.Weights
open import Asking using (_&_)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

pair : Reader Pair
pair ns = one ns >>= λ (p , ns) → one ns >>= λ (q , ns) → just ((p , q) , ns)

-- A pair for each name, or nothing if the number is wrong
table : (w : Nat) → List Pair → Maybe (Table w)
table zero    []       = just tt
table zero    (_ ∷ _)  = nothing
table (suc w) []       = nothing
table (suc w) (p ∷ ps) = table w ps >>= λ T → just (T , p)

Weighted : Set
Weighted = Σ Request λ r → Table (Request.names r)

weighted : List Nat → Maybe Weighted
weighted ns = one ns >>= λ (w , ns) → several pair w ns >>= λ (ps , ns) → CA27E-request ns >>= λ r → table (Request.names r) ps >>= λ T → just (r , T)

shown-only : (w j : Nat) (σ : Store w) → Selection w j → Weights w σ → Val j → Val w → Nat
shown-only w j σ s W v θ = if-shown (same-tuple j v (picked w j s θ))
  where
  if-shown : Bool → Nat
  if-shown true  = row-weight w σ W θ
  if-shown false = 0

number : Nat → String
number n = primShowNat n & "\n"

served : Char → Weighted → String
served e (request w ds j s v , T) = by (solve w ds)
  where
  answer : Char → (σ : Store w) → Weights w σ → String
  answer 'w' σ W = number (fibre w j σ (as-row w j s) W v)
  answer 's' σ W = primShowNat (fixed w j σ (as-row w j s) W v) & " " & number (hidden-sum w j σ (as-row w j s) W)
  answer 'l' σ W = number (weight-of w j σ (as-row w j s) (row-weight w σ W) v)
  answer 'b' σ W = number (total (shown-only w j σ s W v) (listed w σ))
  answer 'a' σ W = number (whole w σ W)
  -- The signs are gone from the store that is asked, but the weights are the same.
  answer 'x' σ W = number (fibre w j (unsigned w j σ) (as-row w j s) (taken w (unsigned w j σ) T) v)
  answer _   σ W = "not a request\n"
  by : Maybe (Store w) → String
  by nothing  = "no row\n"
  by (just σ) = answer e σ (taken w σ T)

line : List Char → String
line []       = ""
line (e ∷ cs) = answer (numbers (suc (length cs)) cs >>= weighted)
  where
  length : List Char → Nat
  length []       = 0
  length (_ ∷ cs) = suc (length cs)
  answer : Maybe Weighted → String
  answer (just r) = served e r
  answer nothing  = "not a request\n"

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []       = ""
  each (l ∷ ls) = line l & each ls
