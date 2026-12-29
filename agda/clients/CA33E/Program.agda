{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33E, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   e    CA31R's client and then CA32P's way out: the limits at the end, the solves left and the
--        questions for all four that are left
--   i    the same with this step's way out
--   r    the first so many of the six pairs and four triples are answered, and then the ledger is
--        read: 0 and how many answers are lacking, or 1 and the limits for all four and for the union
--   s    fourteen numbers: singles, pairs and triples, and then the same limits
-- For e and i the numbers are the solves for the client, those that are added for the way out, and
-- the questions for all four. For r it is one number. Then comes the family, as in CA31R.Program: how
-- many positions, how many blocks, and the blocks.
module CA33E.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA13H.Language using (Var ; Atom ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA21J.Tuples using (Selection)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger
open import CA30R.Program using (Request ; request ; shown)
open import CA31R.Tight using (three-first)
open import CA30R.Spend using (Question)
import CA32P.Escape as Escape
open Escape using (Outcome ; outcome ; stored ; answer ; six-pairs ; four-triples)
open import CA33E.Interval
import CA33E.Client as Ledgers
open Ledgers using (Told ; needs ; tells ; module Blocks)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList)

private
  infixl 4 _then_
  _then_ : {A B : Set} → Maybe (A × List Nat) → (A → List Nat → Maybe B) → Maybe B
  nothing       then f = nothing
  just (x , ns) then f = f x ns

  a-number : List Nat → Maybe (Nat × List Nat)
  a-number []       = nothing
  a-number (n ∷ ns) = just (n , ns)

  name : (w : Nat) → List Nat → Maybe (Var w × List Nat)
  name w ns = a-number ns then λ x ns → at-place w x ns
    where
    at-place : (w : Nat) → Nat → List Nat → Maybe (Var w × List Nat)
    at-place zero    _       ns = nothing
    at-place (suc w) zero    ns = just (inl tt , ns)
    at-place (suc w) (suc x) ns = at-place w x ns then λ y ns → just (inr y , ns)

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

  read : List Nat → Maybe Request
  read ns = a-number ns then λ j ns → a-number ns then λ n ns → a-family j n ns then λ as ns → finished (request j n as) ns
    where
    finished : Request → List Nat → Maybe Request
    finished q []      = just q
    finished q (_ ∷ _) = nothing

long : {A : Set} → List A → Nat
long []       = 0
long (_ ∷ xs) = suc (long xs)

of-outcome : Outcome 4 → List Nat
of-outcome (outcome _ (from-to l h) left spare) = l ∷ h ∷ left ∷ spare ∷ []

of-limits : Limits → Limits → List Nat
of-limits (from-to l h) (from-to l′ h′) = 1 ∷ l ∷ h ∷ l′ ∷ h′ ∷ []

first-of : {A : Set} → Nat → List A → List A
first-of zero    _        = []
first-of (suc _) []       = []
first-of (suc k) (x ∷ xs) = x ∷ first-of k xs

read-after : {j : Nat} → Nat → Family (Block j) 4 → List Nat
read-after k as = from (each tuples as)
  where
  of : Told → List Nat
  of (needs _ qs) = 0 ∷ suc (long qs) ∷ []
  of (tells f u)  = of-limits f u
  from : Family Nat 4 → List Nat
  from ns = of (Ledgers.read ns (all (first-of k (six-pairs ++ four-triples)) (fresh ns)))
    where
    all : List (Question 4) → Ledger 4 → Ledger 4
    all []       t = t
    all (q ∷ qs) t = all qs (stored t q (answer joint tuples as q))

no-request : String
no-request = "not a request\n"

-- For four blocks only
of-four : ({j : Nat} → Family (Block j) 4 → List Nat) → Maybe Request → String
of-four f (just (request j 4 as)) = shown (f as)
of-four f _                       = no-request

served : Char → List Nat → String
served 'e' (given ∷ more ∷ spare ∷ ns) = of-four (λ as → of-outcome (Escape.Blocks.after-parts three-first nothing (given ∷ []) more spare as)) (read ns)
served 'i' (given ∷ more ∷ spare ∷ ns) = of-four (λ as → of-outcome (Blocks.after-parts three-first nothing (given ∷ []) more spare as)) (read ns)
served 'r' (k ∷ ns)                    = of-four (read-after k) (read ns)
served 's' (w ∷ x ∷ y ∷ z ∷ wx ∷ wy ∷ wz ∷ xy ∷ xz ∷ yz ∷ wxy ∷ wxz ∷ wyz ∷ xyz ∷ []) = shown (of-limits (four-limits c) (union-limits c))
  where c = proper w x y z wx wy wz xy xz yz wxy wxz wyz xyz
served _   _                           = no-request

line : List Char → String
line []       = ""
line (e ∷ cs) = by (numbers (suc (long cs)) cs)
  where
  by : Maybe (List Nat) → String
  by (just ns) = served e ns
  by nothing   = no-request

program : String → String
program input = every (lines (primStringToList input))
  where
  every : List (List Char) → String
  every []       = ""
  every (l ∷ ls) = line l & every ls
