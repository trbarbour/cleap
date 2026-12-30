{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35K, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   p    what is known after the opening and after each turn, and in the end each question that was paid
--   e    only what is known in the end
--   o    only how many questions `once` keeps of all that are offered
-- The first number says how many solves lie between two looks at the limits (0: only between the rounds). The second is 0 if an answer from the
-- queue is kept under the queue's order only, and else it is kept under all six. Then comes the family as in CA31R.Program, and then the turns with their number first. A turn is
--   0 and how many groups of four, and these: all their triples go to the queue
--   1 and the same: each set of members only once
--   2 and so many solves for the client, 3 and so many for the queue
-- The answer: the best limits, how many were paid from the queue, how many were read in vain, how many solves came back, and the
-- certificate as in CA34S.Program. For p then the paid questions with their number first, the earliest first: 0 and the
-- pair, or 1 and the triple. For p and e the last number is how many are still in the queue.
module CA35K.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA13H.Language using (Var ; Atom ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA21J.Tuples using (Selection)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger
open import CA30R.Program using (shown)
open import CA30R.Spend using (Question ; pair ; triple)
open import CA31P.Hints using (Hints)
open import CA31R.Tight using (upper-first)
open import CA32D.Many using (if-gaining)
open import CA33F.Tail using (Asked ; question)
open import CA34H.Cliques using (Four ; four)
open import CA34H.Program using (period-of ; long ; as-number ; zeros-of)
open import CA34S.Program using (in-numbers)
open import CA35K.Queue
open import CA35K.Record using (Kept-under ; one-order ; all-orders)
open import CA35K.Right
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList)

private variable
  j n : Nat

data Order (n : Nat) : Set where
  as-they-come without-repetition : List (Four n) → Order n
  for-client for-queue            : Nat → Order n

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

  a-four : (n : Nat) → List Nat → Maybe (Four n × List Nat)
  a-four n ns = name n ns then λ a ns → name n ns then λ b ns → name n ns then λ c ns → name n ns then λ e ns → just (four a b c e , ns)

  an-order : (n : Nat) → List Nat → Maybe (Order n × List Nat)
  an-order n (0 ∷ k ∷ ns) = so-many (a-four n) k ns then λ fs ns → just (as-they-come fs , ns)
  an-order n (1 ∷ k ∷ ns) = so-many (a-four n) k ns then λ fs ns → just (without-repetition fs , ns)
  an-order n (2 ∷ a ∷ ns) = just (for-client a , ns)
  an-order n (3 ∷ a ∷ ns) = just (for-queue a , ns)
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
in-order : List (Asked n) → List Nat
in-order []       = []
in-order (q ∷ qs) = by (question q)
  where
  by : Question _ → List Nat
  by (pair a b)     = 0 ∷ as-number a ∷ as-number b ∷ in-order qs
  by (triple a b c) = 1 ∷ as-number a ∷ as-number b ∷ as-number c ∷ in-order qs

module _ {j n : Nat} (as : Family (Block j) n) (zeros : Hints n) (period : Maybe Nat) (how : Kept-under) (os : List (Order n)) where

  module _ (ns : Family Nat n) where
    open Queued how if-gaining 0 joint tuples as ns upper-first period

    turn-of : Order n → Turn
    turn-of (as-they-come fs)       = all-of fs
    turn-of (without-repetition fs) = once-each fs
    turn-of (for-client a)          = first a
    turn-of (for-queue a)           = second a

    known-in : State → List Nat → List Nat
    known-in s ns = lowest (best (client s)) ∷ highest (best (client s)) ∷ drawn s ∷ wasted s ∷ returned s ∷ in-numbers (C.certificate-now (client s)) ns

    in-the-end : State → List Nat
    in-the-end s = long (paid s) ∷ (in-order (paid s) ++ (long (queue s) ∷ []))

    each-turn : List (Order n) → State → List Nat
    each-turn []       s = known-in s (in-the-end s)
    each-turn (o ∷ os) s = known-in s (each-turn os (turn (turn-of o) s))

    end-only : List (Order n) → State → List Nat
    end-only []       s = known-in s (long (queue s) ∷ [])
    end-only (o ∷ os) s = end-only os (turn (turn-of o) s)

  everything : List Nat
  everything = from (each tuples as)
    where
    from : Family Nat n → List Nat
    from ns = each-turn ns os (Queued.alone how if-gaining 0 joint tuples as ns upper-first period (Queued.C.start how if-gaining 0 joint tuples as ns upper-first period zeros))

  the-end : List Nat
  the-end = from (each tuples as)
    where
    from : Family Nat n → List Nat
    from ns = end-only ns os (Queued.alone how if-gaining 0 joint tuples as ns upper-first period (Queued.C.start how if-gaining 0 joint tuples as ns upper-first period zeros))

offered-in : List (Order n) → List (Four n)
offered-in []                             = []
offered-in (as-they-come fs ∷ os)       = fs ++ offered-in os
offered-in (without-repetition fs ∷ os) = fs ++ offered-in os
offered-in (_ ∷ os)                     = offered-in os

how-of : Nat → Kept-under
how-of zero    = one-order
how-of (suc _) = all-orders

served : Char → (period how : Nat) → Request → String
served 'p' p h (request j n as os) = shown (everything as (zeros-of as) (period-of p) (how-of h) os)
served 'e' p h (request j n as os) = shown (the-end as (zeros-of as) (period-of p) (how-of h) os)
served 'o' _ _ (request j n as os) = shown (long (once (triples-of (offered-in os))) ∷ [])
served _   _ _ _                 = "not a request\n"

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
