{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38L, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The verified core doesn't import it. Here `primForce` takes the
-- place of `force`. A request is a letter and then numbers, as in CA37S.Program:
--   f    the client asks itself, then a probe for each region, in rotation
--   s    the same, the smallest region first
--   a    the regions alone, in rotation: the client asks nothing itself, so each question is a probe
--   b    the regions alone, the smallest one first
-- The first number says who reads the limits at a look. All of them have CA37S's client and its queues, which are brought up to date after each 16th solve.
--   0    CA37S: the test of the whole ledger is made again at each look
--   1    this step: the test is carried from look to look, and a look stops at the first thing that is open (`glance`)
--   2    the same, and a look goes through all that is open (`sweep`)
--   3    no test of the whole ledger: the client's own limits and the sum of the queues, also if there is only one queue
--   4    no test of the whole ledger, and the sum of the queues only if there are two or more, as in CA37S
-- The second number says how many solves lie between two looks at the client's own limits, and the third is the budget for probes. Then come the family, and how many parts
-- the credit has, and these, as in CA37D.Program.
-- The answer begins with the first look and has one after each part: twice the limits that are published, how many probes were paid, and how many solves are left.
-- With a big letter the first of the two are the limits that this look found. And in the end come the number of regions, and for each one its two limits, how many probes were
-- booked to it, how many members it has, and their names. Then each question that was paid with their number first, the earliest first: 0 and the pair, or 1 and the triple.
module CA38L.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA13D.Arithmetic using (choose)
open import CA13H.Language using (Var ; Atom ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA21J.Tuples using (Selection)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Limits ; from-to)
open import CA30R.Program using (shown)
open import CA30R.Spend using (Question ; pair ; triple)
open import CA31E.Resume using (meets)
open import CA31P.Hints using (Hints)
open import CA31R.Tight using (Step ; upper-first)
open import CA32D.Many using (if-gaining)
open import CA33F.Tail using (Known ; Asked ; question)
open import CA34H.Program using (period-of ; long ; as-number ; zeros-of)
open import CA36D.Client using (each-region)
open import CA36D.Regions using (regions)
open import CA37D.Client
open import CA37D.Turns
open import CA31R.Client using (narrower)
open import CA37H.Paced using (Force ; Pace ; waiting ; each-of ; doubled)
open import CA37H.Right using (Lawful)
open import CA36H.Carried using (How ; glance ; sweep ; Carried ; untouched)
open import CA38L.Client
open import CA37S.Queues using (Queue ; queue ; cut-with)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Strict using (primForce ; primForceLemma)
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

worked-out-first : Force
worked-out-first x f = primForce x f

is-lawful : Lawful worked-out-first
is-lawful x f = primForceLemma x f

from-queues : List (Queue n) → List (Region n × Limits)
from-queues []                 = []
from-queues (queue g k _ ∷ ws) = (g , k) ∷ from-queues ws

module _ {j n : Nat} (as : Family (Block j) n) (zeros : Hints n) (period : Maybe Nat) (allowed : Nat) (in-full : Bool) (ns : Family Nat n) (parts : List Nat) (steps : List Step) (last : Known n → List (Asked n)) (policy : Policy) where

  open Carrying worked-out-first if-gaining policy last joint tuples as ns steps period

  private
    -- What this look found, then what is published, which is computed once
    shown-limits : Limits → (Nat → Nat → List Nat) → Limits → List Nat
    shown-limits this-look end (from-to l h) = by in-full this-look
      where
      by : Bool → Limits → List Nat
      by true  (from-to l′ h′) = l′ ∷ h′ ∷ l ∷ h ∷ end l h
      by false _               = l ∷ h ∷ l ∷ h ∷ end l h

    at-last : State → List (Region n × Limits) → List Nat
    at-last s gs = by in-full
      where
      by : Bool → List Nat
      by false = []
      by true  = long gs ∷ each-one (paid-for (booked (place s))) gs (long (paid s) ∷ earliest-first (paid s) [])

  pace : Pace
  pace = each-of 16

  private
    -- A look, and then the next part. `see` says what a look reads, and what it leaves for the next one.
    module Looks {C : Set} (see : Queued → C → (Limits → C → List Nat) → List Nat) where
      after : List Nat → Running → Maybe Limits → C → List Nat
      after ps r@(running p w@(queued s ws) left) before c = see w c from
        where
        more : List Nat → Limits → C → List Nat
        more []       k c = at-last s (from-queues ws)
        more (a ∷ ps) k c = after ps (run (left + a) p w) (just k) c
        upto : Maybe Limits → Limits → Limits
        upto nothing  now = now
        upto (just k) now = narrower k now
        from : Limits → C → List Nat
        from now c = published-as (upto before now)
          where
          published-as : Limits → List Nat
          published-as k = shown-limits now (λ _ _ → probed s ∷ left ∷ more ps k c) k

  -- With no test of the whole ledger. `always`: the sum is read if there is one queue only, too.
  without-test : (always : Bool) → List Nat
  without-test always = Looks.after {C = ⊤} (λ w c k → k (limits-of w) c) parts (running pace (begin-queued zeros allowed) 0) nothing tt
    where
    limits-of : Queued → Limits
    limits-of w@(queued s ws) = choose always (sum-limits w) (by (best (client s)))
      where
      by : Limits → Limits
      by k = choose (meets k) k (cut-with ws k)

  -- CA37S's own functions
  tested-anew : List Nat
  tested-anew = after parts (begin-publishing pace zeros allowed)
    where
    after : List Nat → Publishing → List Nat
    after ps x@(publishing (running _ w@(queued s ws) left) k) = shown-limits (queue-limits w) (λ _ _ → probed s ∷ left ∷ more ps) k
      where
      more : List Nat → List Nat
      more []       = at-last s (from-queues ws)
      more (a ∷ ps) = after ps (publish a x)

  -- And this step's
  carried-along : How → List Nat
  carried-along how = after parts (begin-carrying how pace zeros allowed)
    where
    after : List Nat → Carrying → List Nat
    after ps x@(carrying (publishing (running _ w@(queued s ws) left) k) c) = shown-limits (reading-of w c) (λ _ _ → probed s ∷ left ∷ more ps) k
      where
      more : List Nat → List Nat
      more []       = at-last s (from-queues ws)
      more (a ∷ ps) = after ps (grant (a , how) x)

served : Char → (who period allowed : Nat) → Request → String
served e w p b (request j n as parts) = by e
  where
  way : Bool → Family Nat n → List Step → (Known n → List (Asked n)) → Policy → List Nat
  way full ns steps last policy = with-who w
    where
    with-who : Nat → List Nat
    with-who 0 = tested-anew as (zeros-of as) (period-of p) b full ns parts steps last policy
    with-who 1 = carried-along as (zeros-of as) (period-of p) b full ns parts steps last policy glance
    with-who 2 = carried-along as (zeros-of as) (period-of p) b full ns parts steps last policy sweep
    with-who 3 = without-test as (zeros-of as) (period-of p) b full ns parts steps last policy true
    with-who _ = without-test as (zeros-of as) (period-of p) b full ns parts steps last policy false
  turned alone : Policy → Bool → String
  turned policy full = shown (with-client (each tuples as))
    where
    with-client : Family Nat n → List Nat
    with-client ns = way full ns upper-first (tail-of if-gaining ns) policy
  alone policy full = shown (way full (each tuples as) [] (λ _ → []) policy)
  by : Char → String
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
  answered : Nat → Nat → Nat → Maybe Request → String
  answered w p b nothing  = "not a request\n"
  answered w p b (just q) = served e w p b q

  by : Maybe (List Nat) → String
  by (just (w ∷ p ∷ b ∷ ns)) = answered w p b (read-all ns)
  by _                       = "not a request\n"

program : String → String
program input = every (lines (primStringToList input))
  where
  every : List (List Char) → String
  every []       = ""
  every (l ∷ ls) = line l & every ls
