{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36K, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   p    what is known after the opening and after each move, and in the end each question that was paid
--   e    only what is known in the end
--   t    as p, and with each look also what the ledger alone tells: its limits, and the plan with the choice for each member
-- The first number says how many solves of the client lie between two looks at the limits (0: only between the rounds). The second is the choice of
-- earlier members: 0 for CA32D's `if-gaining`, and else `all-earlier`. Then comes the family as in CA31R.Program, and then the moves with their
-- number first. A move is
--   0 and how many triples, and these: they go to the queue
--   1 and so many solves for the client
--   2 and so many for the queue, with a look after each
--   3 and so many for the queue, with one look after all of them
-- The answer: the best limits, how many were paid from the queue, how many were read in vain, how many solves came back, and the
-- certificate as in CA34S.Program. For p and t then the paid questions with their number first, the earliest first: 0 and the
-- pair, or 1 and the triple. The last number is how many are still in the queue.
-- An answer from the queue is kept under all orders of its members.
module CA36K.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA13H.Language using (Var ; Atom ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA21J.Tuples using (Selection)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each ; everyone)
open import CA30R.Ledger
open import CA30R.Program using (shown)
open import CA30R.Spend using (Question ; pair ; triple)
open import CA31P.Hints using (Hints)
open import CA31R.Tight using (upper-first)
open import CA30E.Plan using (in-order)
open import CA31D.Two using (Near ; near ; possible)
open import CA32D.Many using (Choice ; if-gaining ; all-earlier ; kept ; most-shared)
open import CA32R.Combined using (many-bounds)
open import CA33F.Tail using (Asked ; question ; plain)
open import CA34H.Program using (period-of ; long ; as-number ; zeros-of)
open import CA34S.Program using (in-numbers)
open import CA35K.Record using (all-orders)
open import CA36K.Right using (module Grouped)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList)

private variable
  j n : Nat

data Order (n : Nat) : Set where
  offered                            : List (Asked n) → Order n
  for-client for-queue for-group     : Nat → Order n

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

  so-many : {A : Set} → (List Nat → Maybe (A × List Nat)) → Nat → List Nat → Maybe (List A × List Nat)
  so-many read zero    ns = just ([] , ns)
  so-many read (suc k) ns = read ns then λ a ns → so-many read k ns then λ as ns → just (a ∷ as , ns)

  a-triple : (n : Nat) → List Nat → Maybe (Asked n × List Nat)
  a-triple n ns = name n ns then λ a ns → name n ns then λ b ns → name n ns then λ c ns → just (plain (triple a b c) , ns)

  an-order : (n : Nat) → List Nat → Maybe (Order n × List Nat)
  an-order n (0 ∷ k ∷ ns) = so-many (a-triple n) k ns then λ qs ns → just (offered qs , ns)
  an-order n (1 ∷ a ∷ ns) = just (for-client a , ns)
  an-order n (2 ∷ a ∷ ns) = just (for-queue a , ns)
  an-order n (3 ∷ a ∷ ns) = just (for-group a , ns)
  an-order n _            = nothing

data Request : Set where
  request : (j n : Nat) → Family (Block j) n → List (Order n) → Request

private
  finished : Request → List Nat → Maybe Request
  finished q []      = just q
  finished q (_ ∷ _) = nothing

  read-all : List Nat → Maybe Request
  read-all ns = a-number ns then λ j ns → a-number ns then λ n ns → a-family j n ns then λ as ns → a-number ns then λ k ns → so-many (an-order n) k ns then λ ws ns → finished (request j n as ws) ns

------------------------------------------------------------------------
in-order-paid : List (Asked n) → List Nat
in-order-paid []       = []
in-order-paid (q ∷ qs) = by (question q)
  where
  by : Question _ → List Nat
  by (pair a b)     = 0 ∷ as-number a ∷ as-number b ∷ in-order-paid qs
  by (triple a b c) = 1 ∷ as-number a ∷ as-number b ∷ as-number c ∷ in-order-paid qs

-- The plan of a ledger, its first member first, and for each member: the place of its own, how many earlier ones are taken together, these, and
-- what is taken off for it.
choices : (which : Choice n) → Ledger n → List Nat
choices {n} which t = members (in-order (planned t) (everyone n)) []
  where
  names : List (Near n) → List Nat → List Nat
  names []             ns = ns
  names ((a , _) ∷ as) ns = as-number a ∷ names as ns

  one : Var n → Nat → List (Near n) → List Nat → List Nat
  one x v as ns = as-number x ∷ long as ∷ names as (v ∷ ns)

  members : {m : Nat} → Family (Var n) m → List Nat → List Nat
  members {zero}  _        ns = ns
  members {suc m} (ps , x) ns = members ps (one x (most-shared which t ps x) (kept (which (possible t) (near t ps x)) (near t ps x)) ns)

module _ {j n : Nat} (as : Family (Block j) n) (zeros : Hints n) (period : Maybe Nat) (which : Choice n) (os : List (Order n)) where

  module _ (ns : Family Nat n) where
    open Grouped all-orders which 0 joint tuples as ns upper-first period

    move-of : Order n → Move
    move-of (offered qs)   = turns (offer qs)
    move-of (for-client a) = turns (first a)
    move-of (for-queue a)  = turns (second a)
    move-of (for-group a)  = group a

    known-in : State → List Nat → List Nat
    known-in s ns = lowest (best (client s)) ∷ highest (best (client s)) ∷ drawn s ∷ wasted s ∷ returned s ∷ in-numbers (C.certificate-now (client s)) ns

    in-the-end : State → List Nat
    in-the-end s = long (paid s) ∷ (in-order-paid (paid s) ++ (long (queue s) ∷ []))

    by-ledger : Bool → State → List Nat → List Nat
    by-ledger false s ns = ns
    by-ledger true  s ns = told (many-bounds which ns′ t)
      where
      ns′ = each tuples as
      t   = C.ledger-now (client s)
      told : Limits → List Nat
      told k = lowest k ∷ highest k ∷ (choices which t ++ ns)

    each-move : Bool → List (Order n) → State → List Nat
    each-move told []       s = known-in s (by-ledger told s (in-the-end s))
    each-move told (o ∷ os) s = known-in s (by-ledger told s (each-move told os (move (move-of o) s)))

    end-only : List (Order n) → State → List Nat
    end-only []       s = known-in s (long (queue s) ∷ [])
    end-only (o ∷ os) s = end-only os (move (move-of o) s)

    opening : State
    opening = begin zeros

  everything : Bool → List Nat
  everything told = from (each tuples as)
    where
    from : Family Nat n → List Nat
    from ns = each-move ns told os (opening ns)

  the-end : List Nat
  the-end = from (each tuples as)
    where
    from : Family Nat n → List Nat
    from ns = end-only ns os (opening ns)

choice-of : Nat → Choice n
choice-of zero    = if-gaining
choice-of (suc _) = all-earlier

served : Char → (period which : Nat) → Request → String
served 'p' p w (request j n as os) = shown (everything as (zeros-of as) (period-of p) (choice-of w) os false)
served 't' p w (request j n as os) = shown (everything as (zeros-of as) (period-of p) (choice-of w) os true)
served 'e' p w (request j n as os) = shown (the-end as (zeros-of as) (period-of p) (choice-of w) os)
served _   _ _ _                   = "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) = by (numbers (suc (long cs)) cs)
  where
  answered : Nat → Nat → Maybe Request → String
  answered p h nothing  = "not a request\n"
  answered p h (just q) = served e p h q

  by : Maybe (List Nat) → String
  by (just (p ∷ h ∷ ns)) = answered p h (read-all ns)
  by _                   = "not a request\n"

program : String → String
program input = every (lines (primStringToList input))
  where
  every : List (List Char) → String
  every []       = ""
  every (l ∷ ls) = line l & every ls
