{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31G, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   m    one table of weights for all blocks. The masses: of the single blocks, the edges, all pairs, and
--        the triples of the forest's parts, and then the lower and the upper limit
--   l    only the lower and the upper limit of these
--   e    the mass of the union, from a list of its tuples
--   d    CA30D's lower and CA29D's upper limit for the numbers of tuples, without the table
--   o    each block has its weights: the two limits if there is a common weight for each tuple. If not, `clash`,
--        the two blocks, counted from the newest, their two weights, and the tuple, the last position first
--   n    wrong on purpose: as o, but the limits by the blocks' own weights without looking for a clash
-- the number of positions and the number of blocks. Then for each block its parent in the forest,
-- 0 for none and k for the k-th block before it, how many names it has, the name at each position,
-- the last one first, how many conditions it has, and each condition: 0 or 1 and a name for "is 0" or
-- "is 1", 2 or 3 and two names for "equal" or "different". Then for o and n the number of its free classes,
-- the newest first, and for each 1 or 0 for negated or not, a name, and its weights for false and true.
-- For m, l, e and d a table comes last, a weight for each tuple in the order of `every`. Name 0 is the newest one.
module CA31G.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA13H.Brute using (every)
open import CA13H.Language using (Var ; Val ; Atom ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA13H.Store using (Store ; solve)
open import CA14C.Project using (size)
open import CA18H.Lists using (total)
open import CA21J.Tuples using (Selection)
open import CA23F.Program using (Reader ; one ; several ; numbers ; truth ; _>>=_)
open import CA27E.Program using (position)
open import CA27F.Union using (Block ; block ; joint)
open import CA29D.Forest using (Family ; Forest ; at ; module Sums) renaming (module Blocks to Numbers)
open import CA29D.OfBlocks using (union-of)
open import CA30D.Triples using (prefixes ; module Corrected ; module Blocks)
open import CA30G.Program using (with-pair ; names-in ; pairs-in ; firsts ; seconds)
open import CA30G.Represent using (free ; signs-of ; Pairs)
open import CA31G.Combine using (Weighted ; weighted ; gives)
open import CA31G.Exact using (Every)
open import CA31G.OfBlocks
open import Asking using (_&_)
open import Agda.Builtin.Bool using (Bool)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

private variable
  j n : Nat

------------------------------------------------------------------------
-- 1. Reading

name : (w : Nat) → Reader (Var w)
name w ns = one ns >>= λ (x , ns) → position w x >>= λ x → just (x , ns)

selection : (w j : Nat) → Reader (Selection w j)
selection w zero    ns = just (tt , ns)
selection w (suc j) ns = name w ns >>= λ (x , ns) → selection w j ns >>= λ (s , ns) → just ((s , x) , ns)

condition : (w : Nat) → Reader (Atom w)
condition w ns = one ns >>= λ (r , ns) → name w ns >>= λ (x , ns) → by r x ns
  where
  by : Nat → Var w → Reader (Atom w)
  by 0 x ns = just (x is false , ns)
  by 1 x ns = just (x is true , ns)
  by 2 x ns = name w ns >>= λ (y , ns) → just (x ≐ y , ns)
  by 3 x ns = name w ns >>= λ (y , ns) → just (x ≢ y , ns)
  by _ x ns = nothing

a-block : (j : Nat) → Reader (Block j)
a-block j ns = one ns >>= λ (w , ns) → selection w j ns >>= λ (s , ns) → one ns >>= λ (k , ns) → several (condition w) k ns >>= λ (cs , ns) → just (block w s cs , ns)

parent : (n : Nat) → Reader (Maybe (Var n))
parent n ns = one ns >>= λ { (zero , ns) → just (nothing , ns) ; (suc k , ns) → position n k >>= λ i → just (just i , ns) }

a-family : {X : Set} → Reader X → (n : Nat) → Reader (Forest n × Family X n)
a-family member zero    ns = just ((tt , tt) , ns)
a-family member (suc n) ns = a-family member n ns >>= λ ((F , xs) , ns) → parent n ns >>= λ (o , ns) → member ns >>= λ (x , ns) → just (((F , o) , (xs , x)) , ns)

-- A block without a row has no class and shows nothing.
with-weights : (j : Nat) → Reader (WeightedBlock j)
with-weights j ns = a-block j ns >>= λ (b , ns) → one ns >>= λ (k , ns) → several with-pair k ns >>= λ (given , ns) → by b given (solve (Block.names b) (Block.says b)) >>= λ x → just (x , ns)
  where
  by : (b : Block j) → List ((Bool × Nat) × (Nat × Nat)) → Maybe (Store (Block.names b)) → Maybe (WeightedBlock j)
  by b []      nothing  = just (weighted b λ _ → 0)
  by b (_ ∷ _) nothing  = nothing
  by b given   (just σ) = names-in _ (free _ σ) (firsts given) >>= λ R → pairs-in (free _ σ) (seconds given) >>= λ P → signs-of _ σ R >>= λ _ → just (by-signs b σ R P)

finished : {A : Set} → Maybe (A × List Nat) → Maybe A
finished (just (a , [])) = just a
finished _               = nothing

-- The weight of a tuple, from the table: a tree of numbers, so that a tuple is found in j steps
Table : Nat → Set
Table zero    = Nat
Table (suc j) = Table j × Table j

look-up : (j : Nat) → Table j → Val j → Nat
look-up zero    t       _           = t
look-up (suc j) (s , t) (v , false) = look-up j s v
look-up (suc j) (s , t) (v , true)  = look-up j t v

-- The tuples with the last position 0 come first.
a-table : (j : Nat) → Reader (Table j)
a-table zero    ns = one ns
a-table (suc j) ns = a-table j ns >>= λ (s , ns) → a-table j ns >>= λ (t , ns) → just ((s , t) , ns)

------------------------------------------------------------------------
-- 2. Printing

shown-numbers : List Nat → String
shown-numbers []       = "\n"
shown-numbers (n ∷ []) = primShowNat n & "\n"
shown-numbers (n ∷ ns) = primShowNat n & " " & shown-numbers ns

bits : (j : Nat) → Val j → List Nat
bits zero    _           = []
bits (suc j) (v , false) = 0 ∷ bits j v
bits (suc j) (v , true)  = 1 ∷ bits j v

place : (n : Nat) → Var n → Nat
place (suc n) (inl _) = 0
place (suc n) (inr i) = suc (place n i)

masses : Forest n → Family (Block j) n → (Val j → Nat) → String
masses F as w = shown-numbers (S.singles as ∷ S.edges F as ∷ S.pairs as ∷ C.triples (prefixes F) as ∷ C.corrected (prefixes F) as ∷ S.at-most F as ∷ [])
  where
  module S = Sums joint (mass w)
  module C = Corrected joint (mass w)

mass-limits : Forest n → Family (Block j) n → (Val j → Nat) → String
mass-limits F as w = shown-numbers (Corrected.corrected joint (mass w) (prefixes F) as ∷ Sums.at-most joint (mass w) F as ∷ [])

both-limits : Limits → String
both-limits L = shown-numbers (lowest L ∷ highest L ∷ [])

own : {j n : Nat} → Forest n → Family (WeightedBlock j) n → String
own {j} {n} F xs = by (combine xs)
  where
  by : Every (Fits (weight-of xs)) xs ⊎ Clash xs → String
  by (inl _)                 = both-limits (unchecked F xs)
  by (inr (i , k , v , _ , _)) = "clash " & shown-numbers (place n i ∷ place n k ∷ gives (at xs i) v ∷ gives (at xs k) v ∷ bits j v)

or-refused : Maybe String → String
or-refused nothing  = "not a request\n"
or-refused (just t) = t

with-table : ((j n : Nat) → Forest n → Family (Block j) n → (Val j → Nat) → String) → List Nat → String
with-table f ns = or-refused (one ns >>= λ (j , ns) → one ns >>= λ (n , ns) → a-family (a-block j) n ns >>= λ ((F , as) , ns) → finished (a-table j ns) >>= λ t → just (f j n F as (look-up j t)))

by-owners : ((j n : Nat) → Forest n → Family (WeightedBlock j) n → String) → List Nat → String
by-owners f ns = or-refused (one ns >>= λ (j , ns) → one ns >>= λ (n , ns) → finished (a-family (with-weights j) n ns) >>= λ (F , xs) → just (f j n F xs))

served : Char → List Nat → String
served 'm' = with-table λ j n F as w → masses F as w
served 'l' = with-table λ j n F as w → mass-limits F as w
served 'e' = with-table λ j n F as w → shown-numbers (total w (fst (union-of as)) ∷ [])
served 'd' = with-table λ j n F as w → shown-numbers (Blocks.corrected (prefixes F) as ∷ Numbers.at-most F as ∷ [])
served 'o' = by-owners λ j n F xs → own F xs
served 'n' = by-owners λ j n F xs → both-limits (unchecked F xs)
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
