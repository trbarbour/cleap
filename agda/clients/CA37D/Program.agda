{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37D, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The verified core doesn't import it. A request is a
-- letter and then numbers:
--   w    CA36D's client: CA35S's probes for the whole ledger, and limits by region
--   f    probes for each region, in rotation: the region for which least was paid goes first
--   s    probes for each region, the smallest one first
--   a    the regions alone, in rotation: the client asks nothing itself, so each question is a probe
--   b    the regions alone, the smallest one first
-- The first number says how many solves lie between two looks at the client's limits (0: only between the rounds), and the second is the budget for
-- probes. Then comes the family as in CA31R.Program, and then how many parts the credit has, and these.
-- The answer after each part: the client's limits, the limits by region, how many probes were paid, and how many solves are left.
-- With a big letter there comes in the end the number of regions, and for each one its two limits, how many probes were booked to it (always 0 for W), how
-- many members it has, and their names. Then each question that was paid with their number first, the earliest first: 0 and the pair, or 1 and the triple.
module CA37D.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA13H.Language using (Var ; Atom ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA21J.Tuples using (Selection)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Ledger ; Limits ; from-to)
open import CA30R.Program using (shown)
open import CA30R.Spend using (Question ; pair ; triple)
open import CA31P.Hints using (Hints)
open import CA31R.Tight using (Step ; upper-first)
open import CA32D.Many using (if-gaining)
open import CA33F.Tail using (Known ; Asked ; question)
open import CA34H.Program using (period-of ; long ; as-number ; zeros-of)
open import CA36D.Client using (by-region ; each-region) renaming (module Regional to Whole)
open import CA36D.Regions using (regions)
open import CA37D.Client
open import CA37D.Turns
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
  request : (j n : Nat) → Family (Block j) n → (parts : List Nat) → Request

private
  -- The parts are the rest of the line. Their number must be right.
  finished : (j n : Nat) → Family (Block j) n → Nat → List Nat → Maybe Request
  finished j n as k ns = by k ns
    where
    by : Nat → List Nat → Maybe Request
    by zero    []       = just (request j n as ns)
    by (suc k) (_ ∷ ms) = by k ms
    by _       _        = nothing

  read-all : List Nat → Maybe Request
  read-all ns = a-number ns then λ j ns → a-number ns then λ n ns → a-family j n ns then λ as ns → a-number ns then λ k ns → finished j n as k ns

------------------------------------------------------------------------
-- The latest question is the first of the list.
earliest-first : List (Asked n) → List Nat → List Nat
earliest-first []       ns = ns
earliest-first (q ∷ qs) ns = earliest-first qs (by (question q))
  where
  by : Question _ → List Nat
  by (pair a b)     = 0 ∷ as-number a ∷ as-number b ∷ ns
  by (triple a b c) = 1 ∷ as-number a ∷ as-number b ∷ as-number c ∷ ns

each-one : (Region n → Nat) → List (Region n × Limits) → List Nat → List Nat
each-one booked-to []                      ns = ns
each-one booked-to ((g , from-to l h) ∷ gs) ns = l ∷ h ∷ booked-to g ∷ long g ∷ members g
  where
  members : Region _ → List Nat
  members []           = each-one booked-to gs ns
  members (i ∷ others) = as-number i ∷ members others

-- What is printed of a client with states S
module Shown {S : Set} (more : Nat → S × Nat → S × Nat) (own : S → Limits) (regional : S → Limits → Limits) (probes : S → Nat) (at-last : S → List Nat) where

  each-part : List Nat → S × Nat → List Nat
  each-part []       (s , _) = at-last s
  each-part (a ∷ ps) w       = after (more a w)
    where
    after : S × Nat → List Nat
    -- The client's limits are in those by region, and are computed once.
    after (s , left) = looked (own s)
      where
      then-by-region : Limits → Limits → List Nat
      then-by-region (from-to l h) (from-to l′ h′) = l ∷ h ∷ l′ ∷ h′ ∷ probes s ∷ left ∷ each-part ps (s , left)
      looked : Limits → List Nat
      looked k = then-by-region k (regional s k)

module _ {j n : Nat} (as : Family (Block j) n) (zeros : Hints n) (period : Maybe Nat) (allowed : Nat) (in-full : Bool) (ns : Family Nat n) (parts : List Nat) where

  private
    the-regions : Ledger n → (Region n → Nat) → List (Asked n) → List Nat
    the-regions t booked-to qs = by in-full
      where
      by : Bool → List Nat
      by false = []
      by true  = with-all (regions t)
        where
        with-all : List (Region n) → List Nat
        with-all gs = long gs ∷ each-one booked-to (each-region if-gaining ns t gs) (long qs ∷ earliest-first qs [])

  in-whole : List Nat
  in-whole = each-part parts (opening zeros allowed , 0)
    where
    open Whole if-gaining 0 joint tuples as ns upper-first period
    open Shown spend-more limits (λ s → by-region if-gaining ns (its-ledger s)) probed (λ s → the-regions (its-ledger s) (λ _ → 0) (paid s))

  in-turns : List Step → (Known n → List (Asked n)) → Policy → List Nat
  in-turns steps last policy = each-part parts (opening zeros allowed , 0)
    where
    open Regional if-gaining policy last joint tuples as ns steps period
    open Shown spend-more limits (λ s → by-region if-gaining ns (its-ledger s)) probed (λ s → the-regions (its-ledger s) (paid-for (booked (place s))) (paid s))

served : Char → (period allowed : Nat) → Request → String
served e p b (request j n as parts) = by e
  where
  at-once : Bool → String
  at-once full = shown (in-whole as (zeros-of as) (period-of p) b full (each tuples as) parts)
  turned : Policy → Bool → String
  turned policy full = shown (with-client (each tuples as))
    where
    with-client : Family Nat n → List Nat
    with-client ns = in-turns as (zeros-of as) (period-of p) b full ns parts upper-first (tail-of if-gaining ns) policy
  alone : Policy → Bool → String
  alone policy full = shown (in-turns as (zeros-of as) (period-of p) b full (each tuples as) parts [] (λ _ → []) policy)
  by : Char → String
  by 'w' = at-once false
  by 'W' = at-once true
  by 'f' = turned in-rotation false
  by 'F' = turned in-rotation true
  by 's' = turned smallest-first false
  by 'S' = turned smallest-first true
  by 'a' = alone in-rotation false
  by 'A' = alone in-rotation true
  by 'b' = alone smallest-first false
  by 'B' = alone smallest-first true
  by _   = "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) = by (numbers (suc (long cs)) cs)
  where
  answered : Nat → Nat → Maybe Request → String
  answered p b nothing  = "not a request\n"
  answered p b (just q) = served e p b q

  by : Maybe (List Nat) → String
  by (just (p ∷ b ∷ ns)) = answered p b (read-all ns)
  by _                   = "not a request\n"

program : String → String
program input = every (lines (primStringToList input))
  where
  every : List (List Char) → String
  every []       = ""
  every (l ∷ ls) = line l & every ls
