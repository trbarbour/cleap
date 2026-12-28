{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32G, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The verified core
-- doesn't import it. A request is a letter and then numbers:
--   m    the masses as products: of the single blocks, the edges, all pairs, and the triples of the forest's parts, and
--        then the lower and the upper limit
--   l    only the lower and the upper limit of these
--   k    the same two limits from lists of tuples, as CA31G
--   e    the mass of the union, from a list of its tuples
--   s    over all pairs of blocks: the names of the joint blocks, their conditions, their free classes that are seen, and their tuples
--   w    wrong on purpose: as l, but a hidden class counts with the weights 1 and 1
-- The numbers are CA31G's: positions, blocks, and each block with its parent in the forest. Last come two weights for each
-- position, for false and for true, the last position first.
module CA32G.Program where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_)
open import CA12D.Program using (lines)
open import CA13H.Language using (Val)
open import CA13H.Store using (Store ; solve)
open import CA14C.Project using (size)
open import CA15D.Rows using (Row)
open import CA18H.Lists using (total)
open import CA23F.Program using (Reader ; one ; numbers ; _>>=_)
open import CA24K.Classes using (as-row ; older ; mentions ; free-classes)
open import CA24K.Image using (nought)
open import CA27F.Union using (Block ; names ; selected ; says ; joint ; tuples)
open import CA29D.Forest using (Family ; Forest ; module Sums)
open import CA29D.OfBlocks using (union-of)
open import CA29F.Weights using (Table)
open import CA30D.Triples using (prefixes ; module Corrected)
open import CA31G.OfBlocks using (mass)
open import CA31G.Program using (a-block ; a-family ; finished ; or-refused ; shown-numbers)
open import CA32G.Product
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList)

private variable
  j n : Nat

a-table : (j : Nat) → Reader (Table j)
a-table zero    ns = just (tt , ns)
a-table (suc j) ns = one ns >>= λ (p , ns) → one ns >>= λ (q , ns) → a-table j ns >>= λ (P , ns) → just ((P , (p , q)) , ns)

-- Twice for each hidden class
hidden-twice : (w j : Nat) → Store w → Row w j → Nat
hidden-twice zero    j σ             r = 1
hidden-twice (suc w) j (σ , just h)  r = hidden-twice w j σ (older w j h r)
hidden-twice (suc w) j (σ , nothing) r = by (mentions w j r) (hidden-twice w j σ (older w j nought r))
  where
  by : Bool → Nat → Nat
  by true  k = k
  by false k = k + k

every-class : Table j → Block j → Nat
every-class {j} P b = by (solve (names b) (says b))
  where
  by : Maybe (Store (names b)) → Nat
  by nothing  = 0
  by (just σ) = product-mass P b * hidden-twice (names b) j σ (as-row (names b) j (selected b))

limits-by : (Block j → Nat) → Forest n → Family (Block j) n → String
limits-by f F as = shown-numbers (Corrected.corrected joint f (prefixes F) as ∷ Sums.at-most joint f F as ∷ [])

masses : Forest n → Family (Block j) n → Table j → String
masses F as P = shown-numbers (S.singles as ∷ S.edges F as ∷ S.pairs as ∷ C.triples (prefixes F) as ∷ lower-limit P F as ∷ upper-limit P F as ∷ [])
  where
  module S = Sums joint (product-mass P)
  module C = Corrected joint (product-mass P)

sizes : Family (Block j) n → String
sizes {j} as = shown-numbers (over names ∷ over (λ b → size (says b)) ∷ over (λ b → seen (free-classes (names b) j (selected b) (says b))) ∷ over tuples ∷ [])
  where
  over : (Block j → Nat) → Nat
  over f = Sums.pairs joint f as
  seen : Maybe Nat → Nat
  seen nothing  = 0
  seen (just c) = c

request : ((j n : Nat) → Forest n → Family (Block j) n → Table j → String) → List Nat → String
request f ns = or-refused (one ns >>= λ (j , ns) → one ns >>= λ (n , ns) → a-family (a-block j) n ns >>= λ ((F , as) , ns) → finished (a-table j ns) >>= λ P → just (f j n F as P))

served : Char → List Nat → String
served 'm' = request λ j n F as P → masses F as P
served 'l' = request λ j n F as P → shown-numbers (lower-limit P F as ∷ upper-limit P F as ∷ [])
served 'k' = request λ j n F as P → limits-by (mass (weigh j P)) F as
served 'e' = request λ j n F as P → shown-numbers (total (weigh j P) (fst (union-of as)) ∷ [])
served 's' = request λ j n F as P → sizes as
served 'w' = request λ j n F as P → limits-by (every-class P) F as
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
