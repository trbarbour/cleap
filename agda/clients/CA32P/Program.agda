{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32P, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   e    CA31R's client and then the way out: the best limits of the client and how many solves
--        are left, and then the limits at the end, the solves left and the questions for the four left
--   t    the number by a table of all rows, for any number of blocks: each tuple is marked in a
--        tree with a place for each one, and the marks are counted
-- For e the numbers are the solves for the client, those that are added for the way out, and the
-- questions for the four. The checkpoints are between the rounds. Then comes the family, as in
-- CA31R.Program: how many positions, how many blocks, and the blocks.
module CA32P.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA13H.Language using (Val ; Var ; Atom ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA21J.Tuples using (Selection)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA27F.Controls using (table)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger
open import CA30R.Program using (Request ; request ; shown)
open import CA31R.Tight using (three-first ; module Tight)
open import CA32P.Escape
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Nat using (_-_)
open import Agda.Builtin.String using (String ; primStringToList)

private variable
  n : Nat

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

-- A place for each tuple of j bits
Marked : Nat → Set
Marked zero    = Bool
Marked (suc j) = Marked j × Marked j

unmarked : (j : Nat) → Marked j
unmarked zero    = false
unmarked (suc j) = unmarked j , unmarked j

mark : (j : Nat) → Val j → Marked j → Marked j
mark zero    _           _       = true
mark (suc j) (v , false) (l , r) = mark j v l , r
mark (suc j) (v , true)  (l , r) = l , mark j v r

marks : (j : Nat) → Marked j → Nat
marks zero    false   = 0
marks zero    true    = 1
marks (suc j) (l , r) = marks j l + marks j r

by-marks : {j n : Nat} → Family (Block j) n → Nat
by-marks {j} as = marks j (each-block as (unmarked j))
  where
  each-row : List (Val j) → Marked j → Marked j
  each-row []       m = m
  each-row (v ∷ vs) m = each-row vs (mark j v m)
  each-block : {n : Nat} → Family (Block j) n → Marked j → Marked j
  each-block {zero}  _        m = m
  each-block {suc n} (as , a) m = each-block as (each-row (table j a) m)

both-ends : {j : Nat} → Nat → Nat → Nat → Family (Block j) 4 → List Nat
both-ends given more spare as = from (each tuples as)
  where
  from : Family Nat 4 → List Nat
  from ns = by (T.resume given T.start)
    where
    module T = Tight joint tuples as ns three-first nothing
    told : Limits → Nat → Outcome 4 → List Nat
    told (from-to l h) left (outcome _ (from-to l′ h′) left′ spare′) = l ∷ h ∷ left ∷ l′ ∷ h′ ∷ left′ ∷ spare′ ∷ []
    by : T.Account → List Nat
    by (c , left) = told (T.best c) left (Attempt.attempt joint tuples as ns (T.ledger-of c) (T.best c) (left + more) spare)

no-request : String
no-request = "not a request\n"

escaped : Nat → Nat → Nat → Maybe Request → String
escaped given more spare (just (request j 4 as)) = shown (both-ends given more spare as)
escaped given more spare _                       = no-request

listed : Maybe Request → String
listed (just (request j n as)) = shown (by-marks as ∷ [])
listed nothing                 = no-request

served : Char → List Nat → String
served 'e' (given ∷ more ∷ spare ∷ ns) = escaped given more spare (read ns)
served 't' ns                          = listed (read ns)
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
