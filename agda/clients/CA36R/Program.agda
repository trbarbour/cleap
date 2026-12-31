{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36R, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The verified core doesn't import it. A line is a
-- letter and then numbers: how many solves lie between two looks of the client at its limits (0: only between the rounds), its budget for
-- probes, its credit, how many turns there are, both budgets of each turn, and the family as in CA31R.Program.
--   o          CA35S's client alone
--   F, P, J    the same, and then this step's turns. The fours are grouped by frequency, by their oldest three, or each is a fresh join
--   A          this step's turns alone: the client has no credit, and the limits say nothing
-- These print the limits, and where the count stands: 0 if the limits meet, 1 and five blocks that are named, 2 and how many pairs and triples
-- are lacking, 3 and how many fours, or 4 if nobody asked. Then come how many questions the client paid, how many were paid in all, and each of
-- them, the earliest first: 0 and the pair, or 1 and the triple. Then how many fours were paid, and each one with its answer. The newest block is 0.
--   X          the number by CA29D's direct count: each choice of members is solved
--   S          the same count, but it doesn't go on from members that share nothing. There is no theorem for it
-- These print the number alone. None of the numbers before the family matters for them.
module CA36R.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import Agda.Builtin.Nat using (_-_)
open import CA13H.Language using (Var ; Atom ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA15C.Finite using (size)
open import CA21J.Tuples using (Selection)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Forest using (Family ; module Blocks)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Ledger ; Limits ; from-to ; fresh)
open import CA30R.Program using (shown)
open import CA30R.Spend using (Question ; pair ; triple)
open import CA31P.Hints using (Hints)
open import CA31R.Tight using (upper-first)
open import CA32D.Many using (if-gaining)
open import CA32E.Ready using (with-zeros)
open import CA33D.Classes using (all-singles)
open import CA33F.Tail using (ledger)
open import CA34H.Program using (period-of ; as-number ; zeros-of)
open import CA35S.Client using (module Closing)
open import CA36F.Batch using (Plan ; by-frequency ; by-prefix)
open import CA36R.After using (each-question)
open import CA36R.Client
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

  budgets : Nat → List Nat → Maybe (List (Nat × Nat) × List Nat)
  budgets zero    ns = just ([] , ns)
  budgets (suc k) ns = a-number ns then λ a ns → a-number ns then λ b ns → budgets k ns then λ gs ns → just ((a , b) ∷ gs , ns)

------------------------------------------------------------------------
-- What is printed. The latest payment is the first of its list.

questions : List (Question n) → List Nat → List Nat
questions []                  ns = ns
questions (pair a b ∷ qs)     ns = questions qs (0 ∷ as-number a ∷ as-number b ∷ ns)
questions (triple a b c ∷ qs) ns = questions qs (1 ∷ as-number a ∷ as-number b ∷ as-number c ∷ ns)

replies : Answers n → List Nat
replies []                        = []
replies ((four a b c e , v) ∷ st) = as-number a ∷ as-number b ∷ as-number c ∷ as-number e ∷ v ∷ replies st

standing : Stand n → List Nat → List Nat
standing settled                      ns = 0 ∷ ns
standing (too-many (five a b c e o))  ns = 1 ∷ as-number a ∷ as-number b ∷ as-number c ∷ as-number e ∷ as-number o ∷ ns
standing (lacks q qs)                 ns = 2 ∷ size (q ∷ qs) ∷ ns
standing (lacks₄ f fs)                ns = 3 ∷ size (f ∷ fs) ∷ ns

told : Limits → List Nat → List Nat
told (from-to l h) ns = l ∷ h ∷ ns

-- `c`: how many questions the client paid
in-numbers : Nat → State n → List Nat
in-numbers c (state _ st k s ps) = told k (standing s (c ∷ size ps ∷ questions ps (size st ∷ replies st)))

------------------------------------------------------------------------
-- Direct counting without the choices that share nothing. Each member comes with its number, which isn't 0.

module _ {j : Nat} where
  private
    Members : Set
    Members = List (Block j × Nat)

    kept : Block j → Nat → Members → Members
    kept a zero    ms = ms
    kept a (suc v) ms = (a , suc v) ∷ ms

    each-with : Block j → Members → Members
    each-with a []             = []
    each-with a ((b , _) ∷ ms) = with-joint (joint b a) (each-with a ms)
      where
      with-joint : Block j → Members → Members
      with-joint c ms = kept c (tuples c) ms

    all-of : {n : Nat} → Family (Block j) n → Members
    all-of {zero}  _        = []
    all-of {suc n} (as , a) = kept a (tuples a) (all-of as)

    -- The first argument is at least the length of the list.
    alternating : Nat → Members → Nat
    alternating (suc k) ((a , v) ∷ ms) = (alternating k ms + v) - alternating k (each-with a ms)
    alternating _       _              = 0

  sparse : {n : Nat} → Family (Block j) n → Nat
  sparse {n} as = alternating n (all-of as)

------------------------------------------------------------------------

module _ {j n : Nat} (as : Family (Block j) n) (period : Maybe Nat) (probes credit : Nat) (gs : List (Nat × Nat)) where

  -- Its limits are given twice: its own, and with CA35D's verdict, which is read only for the client alone.
  after-client : (Family Nat n → Ledger n → Limits → Limits → List (Question n) → List Nat) → Family Nat n → List Nat
  after-client f ns = by (fst (spend credit (opening (zeros-of as) probes)))
    where
    open Closing if-gaining 0 joint tuples as ns upper-first period renaming (State to State₀ ; limits to limits₀ ; paid to paid₀ ; begin to begin₀ ; probes to probes₀)
    by : State₀ → List Nat
    by s = f ns (ledger (ledger-of (client s))) (best (client s)) (limits₀ s) (each-question (paid₀ s))

  alone : Family Nat n → Ledger n → Limits → Limits → List (Question n) → List Nat
  alone ns t _ k qs = told k (4 ∷ size qs ∷ size qs ∷ questions qs (0 ∷ []))

  and-then : (List (Four n) → Plan n) → Family Nat n → Ledger n → Limits → Limits → List (Question n) → List Nat
  and-then how ns t k _ qs = in-numbers (size qs) (turns gs (begin t k qs))
    where open Turns how as ns

  from-nothing : Family Nat n → List Nat
  from-nothing ns = in-numbers 0 (turns gs (begin (with-zeros (zeros-of as) (fresh ns)) (from-to 0 (all-singles ns)) []))
    where open Turns by-frequency as ns

data Request : Set where
  request : (j n : Nat) → Family (Block j) n → Maybe Nat → (probes credit : Nat) → List (Nat × Nat) → Request

read-all : List Nat → Maybe Request
read-all ns = a-number ns then λ p ns → a-number ns then λ b ns → a-number ns then λ c ns → a-number ns then λ k ns → budgets k ns then λ gs ns →
  a-number ns then λ j ns → a-number ns then λ n ns → a-family j n ns then λ as ns → finished (request j n as (period-of p) b c gs) ns
  where
  finished : Request → List Nat → Maybe Request
  finished q []      = just q
  finished q (_ ∷ _) = nothing

served : Char → Request → String
served way (request j n as p b c gs) = by way
  where
  numbered : (Family Nat n → List Nat) → String
  numbered f = shown (f (each tuples as))
  by : Char → String
  by 'o' = numbered (after-client as p b c gs (alone as p b c gs))
  by 'F' = numbered (after-client as p b c gs (and-then as p b c gs by-frequency))
  by 'P' = numbered (after-client as p b c gs (and-then as p b c gs by-prefix))
  by 'J' = numbered (after-client as p b c gs (and-then as p b c gs (λ _ → [])))
  by 'A' = numbered (from-nothing as p b c gs)
  by 'X' = shown (Blocks.exactly as ∷ [])
  by 'S' = shown (sparse as ∷ [])
  by _   = "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) = by (numbers (suc (size cs)) cs)
  where
  answered : Maybe Request → String
  answered nothing  = "not a request\n"
  answered (just q) = served e q

  by : Maybe (List Nat) → String
  by nothing   = "not a request\n"
  by (just ns) = answered (read-all ns)

program : String → String
program input = every (lines (primStringToList input))
  where
  every : List (List Char) → String
  every []       = ""
  every (l ∷ ls) = line l & every ls
