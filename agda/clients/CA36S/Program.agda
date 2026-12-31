{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36S, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   f    CA36D's limits by region, read afresh from the ledger at each look
--   k    the same limits, from the parts that are kept
--   j    the same again, and the client's own limits come from CA36H's test, which is carried along with them
--   o    only the client's own limits, to know what the regions cost
-- The first number says how many solves lie between two looks at the client's own limits (0: only between the rounds), the second is the budget for
-- probes, and the third says whether pairs are tested by position first (1) or not (0). Then come the family as in CA36D.Program, how many parts the credit has, and
-- these. The answer after each part: the limits by region, how many probes were paid, and how many solves are left.
-- With F, K and J there come after each part also how many parts there are, and for each one how many regions it is, its limits, how many members it has, and their
-- names. In the end comes each question that was paid with their number first, the earliest first: 0 and the pair, or 1 and the triple.
module CA36S.Program where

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
open import CA33F.Tail using (Asked ; question)
open import CA34H.Program using (period-of ; long ; as-number ; zeros-of)
open import CA36D.Client using (each-region)
open import CA36D.Regions using (regions)
open import CA36H.Carried using (glance)
open import CA36S.Client
open import CA36S.Joined
open import CA36S.Kept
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

each-one : List (List (Var n) × Limits) → List (Part n)
each-one []             = []
each-one ((g , k) ∷ gs) = held g (1 , k) ∷ each-one gs

in-full : List (Part n) → List Nat → List Nat
in-full []                                   ns = ns
in-full (held ms (r , from-to l h) ∷ ps) ns = r ∷ l ∷ h ∷ long ms ∷ members ms
  where
  members : List (Var _) → List Nat
  members []           = in-full ps ns
  members (i ∷ others) = as-number i ∷ members others

data How : Set where
  afresh kept both-kept own : How

module _ {j n : Nat} (as : Family (Block j) n) (zeros : Hints n) (period : Maybe Nat) (allowed : Nat) (how : How) (all : Bool) where

  answers : Family Nat n → List Nat → List Nat
  answers ns parts = by how
    where
    open Joining if-gaining 0 joint tuples as ns upper-first period

    more : Bool → List (Part n) → List Nat → List Nat
    more true  ps more = long ps ∷ in-full ps more
    more false ps more = more

    in-the-end : Bool → State → List Nat
    in-the-end true  s = long (paid s) ∷ in-order (paid s) []
    in-the-end false s = []

    -- `more` is only made if it is asked for.
    looked : Limits → State → Nat → List (Part n) → List Nat → List Nat
    looked (from-to l h) s left ps rest = l ∷ h ∷ probed s ∷ left ∷ more all ps rest

    each-afresh : (State → Limits) → List Nat → State × Nat → List Nat
    each-afresh look []       (s , _) = in-the-end all s
    each-afresh look (a ∷ ps) w       = after-part (spend-more a w)
      where
      after-part : State × Nat → List Nat
      after-part (s , left) = looked (look s) s left (each-one (each-region if-gaining ns (its-ledger s) (regions (its-ledger s)))) (each-afresh look ps (s , left))

    each-kept : List Nat → Watched × Nat → List Nat
    each-kept []       (w , _) = in-the-end all (its-state w)
    each-kept (a ∷ ps) w       = after-part (watch-more a w)
      where
      after-part : Watched × Nat → List Nat
      after-part (w , left) = looked (part-limits w) (its-state w) left (its-parts w) (each-kept ps (w , left))

    each-joined : List Nat → Joined → List Nat
    each-joined []       (joined w _ _) = in-the-end all (its-state w)
    each-joined (a ∷ ps) i              = after-part (grant (a , glance) i)
      where
      after-part : Joined → List Nat
      after-part i@(joined w left _) = looked (joined-limits i) (its-state w) left (its-parts w) (each-joined ps i)

    by : How → List Nat
    by afresh = each-afresh regional parts (opening zeros allowed , 0)
    by both-kept = each-joined parts (begin-joined zeros allowed)
    by own    = each-afresh limits parts (opening zeros allowed , 0)
    by kept   = each-kept parts (begin-watched zeros allowed , 0)

served : Char → (period allowed hints : Nat) → Request → String
served e p b z (request j n as parts) = by e
  where
  zeros : Nat → Hints n
  zeros zero    = []
  zeros (suc _) = zeros-of as
  numbered : How → Bool → String
  numbered h all = shown (answers as (zeros z) (period-of p) b h all (each tuples as) parts)
  by : Char → String
  by 'f' = numbered afresh false
  by 'F' = numbered afresh true
  by 'k' = numbered kept false
  by 'j' = numbered both-kept false
  by 'J' = numbered both-kept true
  by 'o' = numbered own false
  by 'K' = numbered kept true
  by _   = "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) = by (numbers (suc (long cs)) cs)
  where
  replied : Nat → Nat → Nat → Maybe Request → String
  replied p b z nothing  = "not a request\n"
  replied p b z (just q) = served e p b z q

  by : Maybe (List Nat) → String
  by (just (p ∷ b ∷ z ∷ ns)) = replied p b z (read-all ns)
  by _                       = "not a request\n"

program : String → String
program input = every (lines (primStringToList input))
  where
  every : List (List Char) → String
  every []       = ""
  every (l ∷ ls) = line l & every ls
