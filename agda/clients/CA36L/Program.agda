{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36L, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   p    what is known after the opening and after each turn, and in the end each question that was paid
--   e    only what is known in the end
--   s    how many entries for triples the ledger has in the end
-- The first number says how many solves lie between two looks at the limits (0: only between the rounds). The second says which ledger:
--   0 one entry for each triple, 1 CA35K's, where the queue's answers have six entries and the client's own have one, 2 six for all
-- Then come the family and the turns as in CA35K.Program, and the answer is as there.
module CA36L.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA13H.Language using (Var ; Atom ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA21J.Tuples using (Selection)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Limits ; lowest ; highest)
open import CA30R.Program using (shown)
open import CA30R.Spend using (Question ; pair ; triple)
open import CA31P.Hints using (Hints)
open import CA31R.Tight using (upper-first)
open import CA32D.Many using (if-gaining)
open import CA33F.Tail using (Asked ; question ; plain ; ledger)
import CA33F.Tail as Tail
open import CA34H.Cliques using (Four ; four)
open import CA34H.Program using (period-of ; long ; as-number ; zeros-of)
open import CA34S.Program using (in-numbers)
open import CA34S.Certificate using (Certificate)
open import CA35K.Queue
open import CA35K.Record using (all-orders)
open import CA35K.Right using (module Queued)
open import CA36L.Client
open import CA36L.Entries using (stored)
open import CA36L.Import using (stored-in)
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

-- What the printing needs to know of a client with its queue
record Machine (n : Nat) : Set₁ where
  constructor machine
  field
    Carrier  : Set
    begin    : Carrier
    go       : Order n → Carrier → Carrier
    limits   : Carrier → Limits
    of-queue : Carrier → Nat × (Nat × Nat)      -- paid, read in vain, and the solves that came back
    knows    : Carrier → Certificate n
    all-paid : Carrier → List (Asked n)
    waiting  : Carrier → Nat
    kept     : Carrier → Nat

module _ {n : Nat} (M : Machine n) where
  open Machine M

  known-in : Carrier → List Nat → List Nat
  known-in s ns = lowest (limits s) ∷ highest (limits s) ∷ fst (of-queue s) ∷ fst (snd (of-queue s)) ∷ snd (snd (of-queue s)) ∷ in-numbers (knows s) ns

  each-turn : List (Order n) → Carrier → List Nat
  each-turn []       s = known-in s (long (all-paid s) ∷ (in-order (all-paid s) ++ (waiting s ∷ [])))
  each-turn (o ∷ os) s = known-in s (each-turn os (go o s))

  at-end : List (Order n) → Carrier → Carrier
  at-end []       s = s
  at-end (o ∷ os) s = at-end os (go o s)

module _ {j n : Nat} (as : Family (Block j) n) (zeros : Hints n) (period : Maybe Nat) (ns : Family Nat n) where

  one-entry-each six-for-all as-in-CA35K : Machine n

  one-entry-each = machine State (start zeros) (λ o → turn (turn-of o)) (λ s → best (client s)) (λ s → drawn s , wasted s , returned s) (λ s → snd (ledger-of (client s))) paid (λ s → long (queue s))
                           (λ s → long (stored (fst (ledger-of (client s)))))
    where
    open One if-gaining 0 joint tuples as ns upper-first period
    turn-of : Order n → Turn
    turn-of (as-they-come fs)       = offer (Tail.every plain (triples-of fs))
    turn-of (without-repetition fs) = offer (Tail.every plain (once (triples-of fs)))
    turn-of (for-client a)          = first a
    turn-of (for-queue a)           = second a

  six-for-all = machine State (start zeros) (λ o → turn (turn-of o)) (λ s → best (client s)) (λ s → drawn s , wasted s , returned s) (λ s → snd (ledger-of (client s))) paid (λ s → long (queue s))
                        (λ s → long (stored-in (ledger (fst (ledger-of (client s))))))
    where
    open Six if-gaining 0 joint tuples as ns upper-first period
    turn-of : Order n → Turn
    turn-of (as-they-come fs)       = offer (Tail.every plain (triples-of fs))
    turn-of (without-repetition fs) = offer (Tail.every plain (once (triples-of fs)))
    turn-of (for-client a)          = first a
    turn-of (for-queue a)           = second a

  as-in-CA35K = machine State (alone (C.start zeros)) (λ o → turn (turn-of o)) (λ s → best (client s)) (λ s → drawn s , wasted s , returned s) (λ s → snd (ledger-of (client s))) paid (λ s → long (queue s))
                        (λ s → long (stored-in (ledger (fst (ledger-of (client s))))))
    where
    open Queued all-orders if-gaining 0 joint tuples as ns upper-first period
    turn-of : Order n → Turn
    turn-of (as-they-come fs)       = all-of fs
    turn-of (without-repetition fs) = once-each fs
    turn-of (for-client a)          = first a
    turn-of (for-queue a)           = second a

  which-one : Nat → Machine n
  which-one 0 = one-entry-each
  which-one 1 = as-in-CA35K
  which-one _ = six-for-all

served : Char → (period how : Nat) → Request → String
served e p h (request j n as os) = by e
  where
  M : Machine n
  M = which-one as (zeros-of as) (period-of p) (each tuples as) h
  open Machine M
  by : Char → String
  by 'p' = shown (each-turn M os begin)
  by 'e' = shown (of-end (at-end M os begin))
    where
    of-end : Carrier → List Nat
    of-end s = known-in M s (waiting s ∷ [])
  by 's' = shown (kept (at-end M os begin) ∷ [])
  by _   = "not a request\n"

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
