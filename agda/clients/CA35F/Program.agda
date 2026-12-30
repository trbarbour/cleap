{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35F, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then the family as in CA31R.Program: how many
-- positions, how many blocks, and the blocks. For four blocks:
--   e    CA33E's way out, with ten solves and one question for all four: the two limits, the solves and the questions that are left
--   a    the same ten numbers and the interval, and then a fresh join of all four if it is needed (`afresh`)
--   r    the same, but the last question is a restriction to the solved triple of the first three blocks
--   l, h to the triple with the fewest free bits, and with the most
--   w    to the triple that leaves the least to do for the block that isn't in it
--        For these the number of the union, and 1 if the last question was needed
-- For three blocks and any number of others after them, how many tuples each of the others shares with the three:
--   F    each time by a fresh join
--   S    the three are solved once, and each of the others is restricted to that
module CA35F.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA13H.Language using (Var ; Atom ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA21J.Tuples using (Selection)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30R.Ledger using (lowest ; highest)
open import CA30R.Program using (shown)
open import CA31R.Tight using (three-first)
open import CA32P.Escape using (Outcome ; around ; left)
open import CA33E.Client using (module Blocks)
open import CA35F.Fourth
open import CA35F.Solved
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList)

private variable
  j n : Nat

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

  a-family : (j n : Nat) → List Nat → Maybe (Family (Block j) n × List Nat)
  a-family j zero    ns = just (tt , ns)
  a-family j (suc n) ns = a-family j n ns then λ as ns → a-block j ns then λ a ns → just ((as , a) , ns)

data Request : Set where
  request : (j n : Nat) → Family (Block j) n → Request

private
  finished : Request → List Nat → Maybe Request
  finished q []      = just q
  finished q (_ ∷ _) = nothing

  read-all : List Nat → Maybe Request
  read-all ns = a-number ns then λ j ns → a-number ns then λ n ns → a-family j n ns then λ as ns → finished (request j n as) ns

------------------------------------------------------------------------
in-numbers : Answer → List Nat
in-numbers (answer u false) = u ∷ 0 ∷ []
in-numbers (answer u true)  = u ∷ 1 ∷ []

for-four : Char → Family (Block j) 4 → String
for-four 'e' as                          = shown (by (Blocks.after-parts three-first nothing [] 10 1 as))
  where
  by : Outcome 4 → List Nat
  by o = lowest (around o) ∷ highest (around o) ∷ left o ∷ Outcome.spare o ∷ []
for-four 'a' ((((_ , a) , b) , c) , e) = shown (in-numbers (afresh a b c e))
for-four 'r' ((((_ , a) , b) , c) , e) = shown (in-numbers (reusing a b c e first-three))
for-four 'l' ((((_ , a) , b) , c) , e) = shown (in-numbers (reusing a b c e fewest))
for-four 'h' ((((_ , a) , b) , c) , e) = shown (in-numbers (reusing a b c e most))
for-four 'w' ((((_ , a) , b) , c) , e) = shown (in-numbers (reusing a b c e least-work))
for-four _   _                         = "not a request\n"

-- The first three, and the others with the oldest first
record Parted (j : Nat) : Set where
  constructor parted
  field
    first second third : Block j
    others             : List (Block j)

part-from : (n : Nat) → Family (Block j) (suc (suc (suc n))) → List (Block j) → Parted j
part-from zero    (((_ , a) , b) , c) es = parted a b c es
part-from (suc n) (as , e)            es = part-from n as (e ∷ es)

each-of : {A B : Set} → (A → B) → List A → List B
each-of f []       = []
each-of f (x ∷ xs) = f x ∷ each-of f xs

for-more : Char → Parted j → String
for-more 'F' (parted a b c es) = shown (each-of (λ e → tuples (joint (joint (joint a b) c) e)) es)
for-more 'S' (parted a b c es) = shown (by (solve-block (joint (joint a b) c)))
  where
  by : Maybe (Solved _) → List Nat
  by S = each-of (with-solved S) es
for-more _   _                 = "not a request\n"

served : Char → Request → String
served 'F' (request j (suc (suc (suc n))) as)        = for-more 'F' (part-from n as [])
served 'S' (request j (suc (suc (suc n))) as)        = for-more 'S' (part-from n as [])
served l   (request j (suc (suc (suc (suc zero)))) as) = for-four l as
served _   _                                         = "not a request\n"

line : List Char → String
line []       = ""
line (l ∷ cs) = by (numbers (suc (long cs)) cs)
  where
  long : {A : Set} → List A → Nat
  long []       = 0
  long (_ ∷ xs) = suc (long xs)

  answered : Maybe Request → String
  answered nothing  = "not a request\n"
  answered (just q) = served l q

  by : Maybe (List Nat) → String
  by (just ns) = answered (read-all ns)
  by nothing   = "not a request\n"

program : String → String
program input = every (lines (primStringToList input))
  where
  every : List (List Char) → String
  every []       = ""
  every (l ∷ ls) = line l & every ls
