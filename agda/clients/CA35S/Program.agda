{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35S, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   c    the client, and the test when it is done
--   t    the test alone: the client has no question, and its limits say nothing
--   o    CA33F's own client
-- The first number says how many solves lie between two looks at the client's limits (0: only between the rounds), and the second is the budget for
-- probes. Then comes the family as in CA31R.Program, and then how many parts the credit has, and these.
-- The answer after each part: the client's limits, the limits with the verdict, how many probes were paid, and how many solves are left. For o the
-- limits twice and 0 probes. That is all that a small letter prints, and all that is counted and timed: the verdict isn't read where the client
-- doesn't need it. With a big letter (C, T) there comes the verdict in the end, whether it was needed or not: 0 and a number, or 1 and four names, or 2.
-- Then each question that was paid with their number first, the earliest first: 0 and the pair, or 1 and the triple.
module CA35S.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA13H.Language using (Var ; Atom ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA21J.Tuples using (Selection)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Limits ; from-to ; fresh)
open import CA30R.Program using (shown)
open import CA30R.Spend using (Question ; pair ; triple)
open import CA31P.Hints using (Hints)
open import CA31R.Tight using (Step ; upper-first)
open import CA32D.Many using (if-gaining)
open import CA32E.Ready using (with-zeros)
open import CA33D.Classes using (all-singles)
open import CA33F.Tail using (known ; ledger ; Asked ; question ; worth ; module Answer ; module Dropping)
open import CA34H.Program using (period-of ; long ; as-number ; zeros-of)
open import CA35D.Triples using (four ; Verdict ; number-is ; uncovered ; lacking ; verdict ; closed-by)
open import CA35K.Record using (all-orders ; module Keep)
open import CA35S.Client
open import CA35S.Probes using (module Probing)
open import CA35S.Triples using (look-for ; start)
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
in-order : List (Asked n) → List Nat → List Nat
in-order []       ns = ns
in-order (q ∷ qs) ns = in-order qs (by (question q))
  where
  by : Question _ → List Nat
  by (pair a b)     = 0 ∷ as-number a ∷ as-number b ∷ ns
  by (triple a b c) = 1 ∷ as-number a ∷ as-number b ∷ as-number c ∷ ns

said : Verdict n → List Nat → List Nat
said (number-is u)              ns = 0 ∷ u ∷ ns
said (uncovered (four a b c e) _) ns = 1 ∷ as-number a ∷ as-number b ∷ as-number c ∷ as-number e ∷ ns
said (lacking _ _)              ns = 2 ∷ ns

data What : Set where
  end-only questions-too : What

-- What is printed of a state: the client's limits, those with the verdict, the probes, and what comes in the end
record View : Set where
  constructor view
  field
    own with-verdict : Limits
    probes           : Nat
    end              : List Nat

-- After each part of the credit
each-part : {S : Set} → (Nat → S × Nat → S × Nat) → (S → View) → List Nat → S × Nat → List Nat
each-part more look []       (s , _) = View.end (look s)
each-part more look (a ∷ as) w       = after (more a w)
  where
  after : _ → List Nat
  after (s , left) = by (look s)
    where
    by : View → List Nat
    by (view (from-to l h) (from-to l′ h′) p _) = l ∷ h ∷ l′ ∷ h′ ∷ p ∷ left ∷ each-part more look as (s , left)

module _ {j n : Nat} (as : Family (Block j) n) (zeros : Hints n) (period : Maybe Nat) (allowed : Nat) (what : What) (parts : List Nat) where

  in-the-end : Verdict n → List (Asked n) → List Nat
  in-the-end v qs = by what
    where
    by : What → List Nat
    by end-only      = []
    by questions-too = said v (long qs ∷ in-order qs [])

  with-client : Family Nat n → List Nat
  with-client ns = each-part spend-more (λ s → view (best (client s)) (limits s) (probed s) (in-the-end (verdict ns (ledger (ledger-of (client s)))) (paid s))) parts (opening zeros allowed , 0)
    where open Closing if-gaining 0 joint tuples as ns upper-first period

  original : Family Nat n → List Nat
  original ns = each-part add (λ c → view (best c) (best c) 0 []) parts (start-with zeros , 0)
    where open Dropping if-gaining 0 joint tuples as ns upper-first period renaming (start to start-with)

  -- The test alone. Only the single blocks are known, so the number is between 0 and their sum.
  test-alone : Family Nat n → List Nat
  test-alone ns = each-part spend-more (λ s → by (verdict ns (ledger (ledger-of (client s)))) s) parts (begin (opened [] (known (with-zeros zeros (fresh ns)) 0 0)) start allowed , 0)
    where
    widest : Limits
    widest = from-to 0 (all-singles ns)
    open Answer joint tuples as ns using (learn)
    open Keep all-orders joint tuples as ns using (keep)
    open Probing {R = Step} (worth ns) (λ _ → widest) (λ _ _ → []) (λ _ → []) period learn keep (look-for ns)
    by : Verdict n → State → View
    by v s = view widest (closed-by v widest) (probed s) (in-the-end v (paid s))

served : Char → (period allowed : Nat) → Request → String
served e p b (request j n as parts) = by e
  where
  numbered : (Family Nat n → List Nat) → String
  numbered f = shown (f (each tuples as))
  by : Char → String
  by 'c' = numbered (with-client as (zeros-of as) (period-of p) b end-only parts)
  by 'C' = numbered (with-client as (zeros-of as) (period-of p) b questions-too parts)
  by 't' = numbered (test-alone as (zeros-of as) (period-of p) b end-only parts)
  by 'T' = numbered (test-alone as (zeros-of as) (period-of p) b questions-too parts)
  by 'o' = numbered (original as (zeros-of as) (period-of p) b end-only parts)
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
