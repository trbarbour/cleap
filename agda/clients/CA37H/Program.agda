{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37H, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. Here `primForce` takes the place of `force`. A request is a letter and then numbers:
--   l    CA36S's client with both things carried, as it is
--   w    the same through this step's client, which never works ahead
--   s    who is in which part is worked out after some of the solves
--   f    the limits of each part too
-- The first number is the interval for s and f: 1 is after each solve, 2 after each second one, and 0 after the solves 1, 3, 7, 15 and so on. The others are as in
-- CA36S.Program, which they are read like: how many solves lie between two looks at the client's own limits, the budget for probes, whether pairs are tested by position first,
-- the family, and the credit in parts, with a look after each. The answer after each part: the limits by region, how many probes were paid, and how many solves are left.
-- With L, W, S and F there come after each part also how many parts there are, and for each one how many regions it is, its limits, how many members it has, and their
-- names. In the end comes each question that was paid with their number first, the earliest first: 0 and the pair, or 1 and the triple.
module CA37H.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA13H.Language using (Var ; Atom ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA21J.Tuples using (Selection)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Limits ; from-to)
open import CA30R.Program using (shown)
open import CA30R.Spend using (Question ; pair ; triple)
open import CA31P.Hints using (Hints)
open import CA31R.Tight using (upper-first)
open import CA32D.Many using (if-gaining)
open import CA33F.Tail using (Asked ; question ; every)
open import CA34H.Program using (period-of ; long ; as-number ; zeros-of)
open import CA36H.Carried using (How ; glance)
open import CA36S.Kept using (Part ; held)
open import CA37H.Paced
open import CA37H.Right using (Lawful ; module Same)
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
in-order : List (Asked n) → List Nat → List Nat
in-order []       ns = ns
in-order (q ∷ qs) ns = in-order qs (by (question q))
  where
  by : Question _ → List Nat
  by (pair a b)     = 0 ∷ as-number a ∷ as-number b ∷ ns
  by (triple a b c) = 1 ∷ as-number a ∷ as-number b ∷ as-number c ∷ ns

in-full : List (Part n) → List Nat → List Nat
in-full []                                   ns = ns
in-full (held ms (r , from-to l h) ∷ ps) ns = r ∷ l ∷ h ∷ long ms ∷ members ms
  where
  members : List (Var _) → List Nat
  members []           = in-full ps ns
  members (i ∷ others) = as-number i ∷ members others

worked-out-first : Force
worked-out-first x f = primForce x f

is-lawful : Lawful worked-out-first
is-lawful x f = primForceLemma x f

data Way : Set where
  as-it-was : Way
  at-a-pace : Pace → Amount → Way

module _ {j n : Nat} (as : Family (Block j) n) (zeros : Hints n) (period : Maybe Nat) (allowed : Nat) (all : Bool) (parts : List Nat) where

  answers : Family Nat n → Way → List Nat
  answers ns = by
    where
    module P (amount : Amount) = Pacing worked-out-first if-gaining 0 joint tuples as ns upper-first period amount
    open P full using (Joined ; joined ; joined-limits ; its-state ; its-parts ; probed ; paid ; begin-joined ; grants)

    looks : List (Nat × How)
    looks = every (λ a → a , glance) parts

    seen : Joined → List Nat
    seen j@(joined w left _) = with-limits (joined-limits j)
      where
      more : Bool → List Nat
      more true  = long (its-parts w) ∷ in-full (its-parts w) []
      more false = []
      with-limits : Limits → List Nat
      with-limits (from-to l h) = l ∷ h ∷ probed (its-state w) ∷ left ∷ more all

    glued : List (List Nat) → List Nat → List Nat
    glued []         end = end
    glued (v ∷ vs) end = v ++ glued vs end

    -- Only for the comparison, where the client runs once more for this
    in-the-end : Bool → Joined → List Nat
    in-the-end true  (joined w _ _) = long (paid (its-state w)) ∷ in-order (paid (its-state w)) []
    in-the-end false _              = []

    begin = begin-joined zeros allowed

    by : Way → List Nat
    by as-it-was            = glued (lazy-views if-gaining 0 joint tuples as ns upper-first period seen looks begin) (in-the-end all (grants looks begin))
    by (at-a-pace p amount) = glued (P.views amount seen looks (P.going p begin)) (in-the-end all (P.its-joined amount (P.proceeds amount looks (P.going p begin))))

served : Char → (interval period allowed hints : Nat) → Request → String
served e i p b z (request j n as parts) = by e
  where
  zeros : Nat → Hints n
  zeros zero    = []
  zeros (suc _) = zeros-of as
  pace : Nat → Pace
  pace zero    = doubled
  pace (suc i) = each-of (suc i)
  numbered : Way → Bool → String
  numbered w all = shown (answers as (zeros z) (period-of p) b all parts (each tuples as) w)
  by : Char → String
  by 'l' = numbered as-it-was false
  by 'L' = numbered as-it-was true
  by 'w' = numbered (at-a-pace waiting shape) false
  by 'W' = numbered (at-a-pace waiting shape) true
  by 's' = numbered (at-a-pace (pace i) shape) false
  by 'S' = numbered (at-a-pace (pace i) shape) true
  by 'f' = numbered (at-a-pace (pace i) full) false
  by 'F' = numbered (at-a-pace (pace i) full) true
  by _   = "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) = by (numbers (suc (long cs)) cs)
  where
  replied : Nat → Nat → Nat → Nat → Maybe Request → String
  replied i p b z nothing  = "not a request\n"
  replied i p b z (just q) = served e i p b z q

  by : Maybe (List Nat) → String
  by (just (i ∷ p ∷ b ∷ z ∷ ns)) = replied i p b z (read-all ns)
  by _                       = "not a request\n"

program : String → String
program input = each-line (lines (primStringToList input))
  where
  each-line : List (List Char) → String
  each-line []       = ""
  each-line (l ∷ ls) = line l & each-line ls
