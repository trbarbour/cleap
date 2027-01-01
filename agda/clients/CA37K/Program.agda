{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37K, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The verified core doesn't import it. A request is
-- CA36K.Program's: a letter, the client's period, the choice, the family and the moves. New letters:
--   m    after the opening and after each move: both limits with the memory, the solves that are left over since they met, what CA36K prints for its
--        client, and for each block of the plan the ones that are noted as taken, with their number first. In the end the paid questions as there
--   n    the same, but everything noted is forgotten after each move. So only the best number stays, for the same looks
--   M N  as m and n, but only the end, without notes and questions
-- All others are CA36K's: e is its client alone.
module CA37K.Program where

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
open import CA30R.Spend using (triple)
open import CA31P.Hints using (Hints)
open import CA31R.Tight using (upper-first)
open import CA32D.Many using (Choice)
open import CA33F.Tail using (Asked ; plain)
open import CA34H.Program using (period-of ; long ; as-number ; zeros-of)
open import CA34S.Program using (in-numbers)
open import CA35K.Record using (all-orders)
open import CA36K.Program using (Order ; offered ; for-client ; for-queue ; for-group ; in-order-paid ; choice-of) renaming (line to line-before)
open import CA37K.Client
open import CA37K.Recall
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList)

private variable
  j n : Nat

-- The reader is CA36K's, where it is private.
private
  infixl 4 _then_
  _then_ : {A B : Set} → Maybe (A × List Nat) → (A → List Nat → Maybe B) → Maybe B
  nothing       then f = nothing
  just (x , ns) then f = f x ns

  a-number : List Nat → Maybe (Nat × List Nat)
  a-number []       = nothing
  a-number (n ∷ ns) = just (n , ns)

  name : (w : Nat) → List Nat → Maybe (Var w × List Nat)
  name w ns = a-number ns then λ x ns → named w x ns
    where
    named : (w : Nat) → Nat → List Nat → Maybe (Var w × List Nat)
    named zero    _       ns = nothing
    named (suc w) zero    ns = just (inl tt , ns)
    named (suc w) (suc x) ns = named w x ns then λ y ns → just (inr y , ns)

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
-- What is noted, the first block of the plan first

taken-in : Note n → List Nat
taken-in ws = go ws 0 []
  where
  go : Note _ → Nat → List Nat → List Nat
  go []                 k as = k ∷ as
  go ((a , true) ∷ ws)  k as = go ws (suc k) (as-number a ∷ as)
  go ((a , false) ∷ ws) k as = go ws k as

all-notes : {m : Nat} → Family (Var n × Note n) m → List Nat → List Nat
all-notes {m = zero}  _              ns = ns
all-notes {m = suc m} (M , (x , ws)) ns = all-notes M (as-number x ∷ (taken-in ws ++ ns))

module _ {j n : Nat} (as : Family (Block j) n) (zeros : Hints n) (period : Maybe Nat) (which : Choice n) (keeps : Bool) where

  module _ (ns : Family Nat n) where
    open Remembering all-orders which 0 joint tuples as ns upper-first period

    move-of : Order n → Move
    move-of (offered qs)   = turns (offer qs)
    move-of (for-client a) = turns (first a)
    move-of (for-queue a)  = turns (second a)
    move-of (for-group a)  = group a

    after : Order n → Both → Both
    after o b = by keeps (one (move-of o) b)
      where
      by : Bool → Both → Both
      by true  b            = b
      by false (both s L l) = both s (look-is (between L) (nothing-yet (ledger-in s))) l

    known-in : Both → List Nat → List Nat
    known-in (both s L l) ns = lowest (between L) ∷ highest (between L) ∷ l ∷ lowest (best (client s)) ∷ highest (best (client s)) ∷ drawn s ∷ wasted s ∷ returned s ∷ in-numbers (C.certificate-now (client s)) ns

    each-move : List (Order n) → Both → List Nat
    each-move []       b = known-in b (all-notes (memory (seen b)) (long (paid (itself b)) ∷ (in-order-paid (paid (itself b)) ++ (long (queue (itself b)) ∷ []))))
    each-move (o ∷ os) b = known-in b (all-notes (memory (seen b)) (each-move os (after o b)))

    end-only : List (Order n) → Both → List Nat
    end-only []       b = known-in b (long (paid (itself b)) ∷ [])
    end-only (o ∷ os) b = end-only os (after o b)

    from-start : Bool → List (Order n) → List Nat
    from-start true  os = each-move os (started zeros)
    from-start false os = end-only os (started zeros)

  answered : Bool → List (Order n) → List Nat
  answered told os = from (each tuples as)
    where
    from : Family Nat n → List Nat
    from ns = from-start ns told os

served : (keeps told : Bool) (period which : Nat) → Request → String
served keeps told p w (request j n as os) = shown (answered as (zeros-of as) (period-of p) (choice-of w) keeps told os)

ours : (keeps told : Bool) → List Char → String
ours keeps told cs = by (numbers (suc (long cs)) cs)
  where
  read : Nat → Nat → Maybe Request → String
  read p h nothing  = "not a request\n"
  read p h (just q) = served keeps told p h q
  by : Maybe (List Nat) → String
  by (just (p ∷ h ∷ ns)) = read p h (read-all ns)
  by _                   = "not a request\n"

line : List Char → String
line ('m' ∷ cs) = ours true true cs
line ('n' ∷ cs) = ours false true cs
line ('M' ∷ cs) = ours true false cs
line ('N' ∷ cs) = ours false false cs
line cs         = line-before cs

program : String → String
program input = every (lines (primStringToList input))
  where
  every : List (List Char) → String
  every []       = ""
  every (l ∷ ls) = line l & every ls
