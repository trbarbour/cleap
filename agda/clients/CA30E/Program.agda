{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30E, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   b    the chosen forest: the limit, the weight of the forest, and 1 if the test says yes
--   p    its plan: the blocks in order, each with its parent or itself, as names
--   f    as b, but every pair is solved first
--   u    CA29D's limit, from the forest that is given
--   s    CA29D's limit, from the star with the oldest block as its middle
--   o    a list of edges put into order: the plan as for p, or "cycle"
-- For `o` the numbers are how many blocks there are, how many edges, and two names for each
-- edge. For the others they are how many pairs may be solved and then a request of CA29D: the
-- number of positions and the number of blocks. Then for each block its parent, 0 for none
-- and k for the k-th block before it, how many names it has, the name at each position, how many
-- conditions it has, and each condition: 0 or 1 and a name for "is 0" or "is 1", 2 or 3 and two
-- names for "equal" or "different". Name 0 is the newest one, for blocks as well.
module CA30E.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA13H.Language using (Var ; Atom ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA21J.Tuples using (Selection)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Forest using (Family ; Forest ; module Sums)
open import CA30E.Best
open import CA30E.Grow hiding (found)
open import CA30E.Plan
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Nat using (_-_)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

record Request : Set where
  constructor request
  field
    positions blocks : Nat
    given : Forest blocks
    family : Family (Block positions) blocks

private
  infixl 4 _then_
  _then_ : {A B : Set} → Maybe (A × List Nat) → (A → List Nat → Maybe B) → Maybe B
  nothing       then f = nothing
  just (x , ns) then f = f x ns

  a-number : List Nat → Maybe (Nat × List Nat)
  a-number []       = nothing
  a-number (n ∷ ns) = just (n , ns)

  name : (w : Nat) → List Nat → Maybe (Var w × List Nat)
  name w ns = a-number ns then λ x ns → found w x ns
    where
    found : (w : Nat) → Nat → List Nat → Maybe (Var w × List Nat)
    found zero    _       ns = nothing
    found (suc w) zero    ns = just (inl tt , ns)
    found (suc w) (suc x) ns = found w x ns then λ y ns → just (inr y , ns)

  -- The last position is read first.
  selection : (w j : Nat) → List Nat → Maybe (Selection w j × List Nat)
  selection w zero    ns = just (tt , ns)
  selection w (suc j) ns = name w ns then λ x ns → selection w j ns then λ s ns → just ((s , x) , ns)

  condition : (w : Nat) → Nat → List Nat → Maybe (Atom w × List Nat)
  condition w 0 ns = name w ns then λ x ns → just (x is false , ns)
  condition w 1 ns = name w ns then λ x ns → just (x is true , ns)
  condition w 2 ns = name w ns then λ x ns → name w ns then λ y ns → just (x ≐ y , ns)
  condition w 3 ns = name w ns then λ x ns → name w ns then λ y ns → just (x ≢ y , ns)
  condition w _ ns = nothing

  conditions : (w k : Nat) → List Nat → Maybe (Problem w × List Nat)
  conditions w zero    ns = just ([] , ns)
  conditions w (suc k) ns = a-number ns then λ r ns → condition w r ns then λ c ns → conditions w k ns then λ cs ns → just (c ∷ cs , ns)

  a-block : (j : Nat) → List Nat → Maybe (Block j × List Nat)
  a-block j ns = a-number ns then λ w ns → selection w j ns then λ s ns → a-number ns then λ k ns → conditions w k ns then λ cs ns → just (block w s cs , ns)

  parent : (n : Nat) → List Nat → Maybe (Maybe (Var n) × List Nat)
  parent n ns = a-number ns then λ
    { zero    ns → just (nothing , ns)
    ; (suc k) ns → name n (k ∷ ns) then λ i ns → just (just i , ns) }

  a-family : (j n : Nat) → List Nat → Maybe ((Forest n × Family (Block j) n) × List Nat)
  a-family j zero    ns = just ((tt , tt) , ns)
  a-family j (suc n) ns = a-family j n ns then λ (F , as) ns → parent n ns then λ o ns → a-block j ns then λ a ns → just (((F , o) , (as , a)) , ns)

  finished : Request → List Nat → Maybe Request
  finished q []      = just q
  finished q (_ ∷ _) = nothing

  read : List Nat → Maybe Request
  read ns = a-number ns then λ j ns → a-number ns then λ n ns → a-family j n ns then λ (F , as) ns → finished (request j n F as) ns

  name-pairs : (n k : Nat) → List Nat → Maybe (List (Var n × Var n) × List Nat)
  name-pairs n zero    ns = just ([] , ns)
  name-pairs n (suc k) ns = name n ns then λ a ns → name n ns then λ b ns → name-pairs n k ns then λ es ns → just ((a , b) ∷ es , ns)

shown : List Nat → String
shown []       = "\n"
shown (n ∷ []) = primShowNat n & "\n"
shown (n ∷ ns) = primShowNat n & " " & shown ns

number : {n : Nat} → Var n → Nat
number {suc n} (inl _) = 0
number {suc n} (inr i) = suc (number i)

-- The oldest first
plan-shown : {n : Nat} → Plan 0 n → List Nat
plan-shown {n} P = go (forest-of P) (in-order P (everyone n)) []
  where
  above : {m : Nat} → Maybe (Var m) → Family (Var n) m → Var n → Var n
  above nothing  ps x = x
  above (just i) ps x = CA29D.Forest.at ps i
  go : {m : Nat} → Forest m → Family (Var n) m → List Nat → List Nat
  go {zero}  _       _        ns = ns
  go {suc m} (F , o) (ps , x) ns = go F ps (number x ∷ number (above o ps x) ∷ ns)

answer : {n : Nat} → Nat → Grown 0 n n → List Nat
answer all G = by (parts (weights G)) (heaviest G)
  where
  by : Nat → Bool → List Nat
  by w true  = (all - w) ∷ w ∷ 1 ∷ []
  by w false = (all - w) ∷ w ∷ 0 ∷ []

module _ {j : Nat} where
  open Blocks {j}

  from-estimates all-solved : {n : Nat} → Nat → Family (Block j) n → Family Nat n → List Nat
  from-estimates allowed as ns = answer (parts ns) (chosen allowed ns as)
  all-solved {n} allowed as ns = answer (parts ns) (start (shared as) 0 (between-solved (between (at-most-both ns) (named n))))
    where
    between-solved : List (Edge n) → List (Edge n)
    between-solved []       = []
    between-solved (e ∷ es) = insert (measured (shared as) e) (between-solved es)

oldest : (n : Nat) → Maybe (Var n)
oldest zero          = nothing
oldest (suc zero)    = just (inl tt)
oldest (suc (suc n)) = up-one (oldest (suc n))
  where
  up-one : Maybe (Var (suc n)) → Maybe (Var (suc (suc n)))
  up-one (just i) = just (inr i)
  up-one nothing  = nothing

star-of : (n : Nat) → Forest n
star-of zero    = tt
star-of (suc n) = star-of n , oldest n

served : Char → Nat → Request → String
served 'b' allowed (request j n F as) = shown (from-estimates allowed as (each tuples as))
served 'p' allowed (request j n F as) = shown (plan-shown (plan (Blocks.chosen allowed (each tuples as) as)))
served 'f' allowed (request j n F as) = shown (all-solved allowed as (each tuples as))
served 'u' allowed (request j n F as) = shown (Sums.at-most joint tuples F as ∷ [])
served 's' allowed (request j n F as) = shown (Sums.at-most joint tuples (star-of n) as ∷ [])
served _   _       _                  = "not a request\n"

put-in-order : List Nat → String
put-in-order (n ∷ k ∷ ns) = by (name-pairs n k ns)
  where
  shown-plan : Maybe (Plan 0 n) → String
  shown-plan nothing  = "cycle\n"
  shown-plan (just P) = shown (plan-shown P)
  by : Maybe (List (Var n × Var n) × List Nat) → String
  by (just (es , [])) = shown-plan (oriented es)
  by _                = "not a request\n"
put-in-order _ = "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) = by e (numbers (suc (length cs)) cs)
  where
  length : List Char → Nat
  length []       = 0
  length (_ ∷ cs) = suc (length cs)
  ask : Char → Nat → Maybe Request → String
  ask e allowed nothing  = "not a request\n"
  ask e allowed (just q) = served e allowed q
  by : Char → Maybe (List Nat) → String
  by 'o' (just ns)             = put-in-order ns
  by e   (just (allowed ∷ ns)) = ask e allowed (read ns)
  by _   _                     = "not a request\n"

program : String → String
program input = every (lines (primStringToList input))
  where
  every : List (List Char) → String
  every []       = ""
  every (l ∷ ls) = line l & every ls
