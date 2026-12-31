{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36F, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The verified core doesn't import it.
-- A line is a letter, how many requests there are, four numbers for each request, and then the family as in CA31R.Program. The newest block is 0.
--   F       each request a fresh join
--   P, p    groups by the oldest three members of each request, and without groups of one
--   Q, q    groups by frequency, and without groups of one
-- These print how many tuples each four share, in the order of the requests.
--   A, a, B, b    how many requests each group of these plans has, without solving anything
module CA36F.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA13H.Language using (Var ; Atom ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA15C.Finite using (size)
open import CA21J.Tuples using (Selection)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (Block ; block)
open import CA29D.Forest using (Family)
open import CA30R.Program using (shown)
open import CA36F.Batch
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

  -- The members stay numbers until the family has said how many there are.
  data Numbered : Set where
    numbered : (a b c e : Nat) → Numbered

  some : (r : Nat) → List Nat → Maybe (List Numbered × List Nat)
  some zero    ns = just ([] , ns)
  some (suc r) ns = a-number ns then λ a ns → a-number ns then λ b ns → a-number ns then λ c ns → a-number ns then λ e ns → some r ns then λ fs ns → just (numbered a b c e ∷ fs , ns)

  member : (n : Nat) → Nat → Maybe (Var n)
  member zero    _       = nothing
  member (suc n) zero    = just (inl tt)
  member (suc n) (suc i) = by (member n i)
    where
    by : Maybe (Var n) → Maybe (Var (suc n))
    by nothing  = nothing
    by (just x) = just (inr x)

  as-fours : (n : Nat) → List Numbered → Maybe (List (Four n))
  as-fours n []                      = just []
  as-fours n (numbered a b c e ∷ fs) = by (member n a) (member n b) (member n c) (member n e) (as-fours n fs)
    where
    by : Maybe (Var n) → Maybe (Var n) → Maybe (Var n) → Maybe (Var n) → Maybe (List (Four n)) → Maybe (List (Four n))
    by (just a) (just b) (just c) (just e) (just gs) = just (four a b c e ∷ gs)
    by _        _        _        _        _         = nothing

data Request : Set where
  request : (j n : Nat) → Family (Block j) n → List (Four n) → Request

served : Char → Request → String
served l (request j n as fs) = by l
  where
  sizes : Plan n → String
  sizes p = shown (each-of size p)
  by : Char → String
  by 'F' = shown (fresh-all as fs)
  by 'P' = shown (batch as (by-prefix fs) fs)
  by 'p' = shown (batch as (without-single (by-prefix fs)) fs)
  by 'Q' = shown (batch as (by-frequency fs) fs)
  by 'q' = shown (batch as (without-single (by-frequency fs)) fs)
  by 'A' = sizes (by-prefix fs)
  by 'a' = sizes (without-single (by-prefix fs))
  by 'B' = sizes (by-frequency fs)
  by 'b' = sizes (without-single (by-frequency fs))
  by _   = "not a request\n"

read-all : List Nat → Maybe Request
read-all ns = a-number ns then λ r ns → some r ns then λ fs ns → a-number ns then λ j ns → a-number ns then λ n ns → a-family j n ns then λ as ns → finished j n as (as-fours n fs) ns
  where
  finished : (j n : Nat) → Family (Block j) n → Maybe (List (Four n)) → List Nat → Maybe Request
  finished j n as (just fs) [] = just (request j n as fs)
  finished j n as _         _  = nothing

line : List Char → String
line []       = ""
line (l ∷ cs) = by (numbers (suc (size cs)) cs)
  where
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
