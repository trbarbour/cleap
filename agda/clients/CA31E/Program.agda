{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31E, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   r    the best limits, how many solves were paid and how many are left, first for the opened
--        client and then after each part
--   n    the same, with the limits for what is known at the moment instead of the best ones
--   s    everything the client keeps after all parts, and what is left
--   o    the same with CA30R's own test of a question
--   f    CA30R from the start again, with what the parts give together: before the first part, and
--        after each one: the limits, how many were solved and how many are left
--   b    CA30R once, with what all parts give together
-- The numbers are the checkpoints (0: only between the rounds, k: also after every k solves), how
-- many parts there are, each part, and then the family as in CA30R: the number of positions and
-- of blocks, and for each block how many names it has, the name at each position, how many
-- conditions it has, and each condition: 0 or 1 and a name for "is 0" or "is 1", 2 or 3 and two
-- names for "equal" or "different". Name 0 is the newest one.
module CA31E.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA13H.Language using (Var ; Atom ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA21J.Tuples using (Selection)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Forest using (Family ; at)
open import CA30E.Grow using (each ; named)
open import CA30R.Ledger
open import CA30R.Program using (Request ; request ; shown)
open import CA30R.Spend using (Question ; pair ; triple ; open-question ; state ; module Solve)
open import CA31E.Resume
open import CA31E.Splits using (sum)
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

  -- The parts, and what follows them
  parted : (k : Nat) → List Nat → Maybe (List Nat × List Nat)
  parted zero    ns = just ([] , ns)
  parted (suc k) ns = a-number ns then λ a ns → parted k ns then λ as ns → just (a ∷ as , ns)

  finished : Request → List Nat → Maybe Request
  finished q []      = just q
  finished q (_ ∷ _) = nothing

  read : List Nat → Maybe Request
  read ns = a-number ns then λ j ns → a-number ns then λ n ns → a-family j n ns then λ as ns → finished (request j n as) ns

------------------------------------------------------------------------
-- Everything that a client keeps, as numbers

place : Var n → Nat
place {suc n} (inl _) = 0
place {suc n} (inr i) = suc (place i)

due : Maybe Nat → Nat
due nothing  = 0
due (just d) = suc d

question : Question n → List Nat
question (pair a b)     = 2 ∷ place a ∷ place b ∷ []
question (triple a b c) = 3 ∷ place a ∷ place b ∷ place c ∷ []

turn : Round → Nat
turn first  = 1
turn second = 2
turn third  = 3

flat : {A : Set} → (A → List Nat) → List A → List Nat
flat f []       = []
flat f (x ∷ xs) = f x ++ flat f xs

long : {A : Set} → List A → Nat
long []       = 0
long (_ ∷ xs) = suc (long xs)

listed : {A : Set} → (A → List Nat) → List A → List Nat
listed f xs = long xs ∷ flat f xs

whole-ledger : Ledger n → List Nat
whole-ledger {n} t = flat (λ a → flat (λ b → a-cell (look t a b)) (named n)) (named n)
  where
  a-cell : Cell n → List Nat
  a-cell (cell l h ts) = l ∷ h ∷ listed (λ { (a , v) → place a ∷ v ∷ [] }) ts

------------------------------------------------------------------------

period-of : Nat → Maybe Nat
period-of zero    = nothing
period-of (suc k) = just k

module _ {j n : Nat} (as : Family (Block j) n) (period : Maybe Nat) (parts : List Nat) where

  private
    pair-of : Limits → List Nat → List Nat
    pair-of (from-to l h) ns = l ∷ h ∷ ns

    module C (ns : Family Nat n) (ask : Ledger n → Question n → Bool) where
      open Client joint tuples as ns ask period public

      along : (Client → Limits) → Nat → List Nat → Account → List Nat
      along see given ps w@(c , left) = pair-of (see c) ((given - left) ∷ left ∷ more ps)
        where
        more : List Nat → List Nat
        more []       = []
        more (p ∷ ps) = along see (given + p) ps (add p w)

      everything : Account → List Nat
      everything (done t k , left)                   = 0 ∷ left ∷ pair-of k (whole-ledger t)
      everything (waiting t k d q qs rs _ _ , left) = 1 ∷ left ∷ pair-of k (due d ∷ listed question (q ∷ qs) ++ listed (λ r → turn r ∷ []) rs ++ whole-ledger t)

    with-numbers : {A : Set} → (Family Nat n → A) → A
    with-numbers f = f (each tuples as)

  private
    a-run : Nat → List Nat → List Nat
    a-run given more = with-numbers λ ns → told (Solve.run joint tuples as ns given)
      where
      told : {ns : Family Nat n} → Solve.Run joint tuples as ns → List Nat
      told (Solve.run-of (state left _) k) = pair-of k ((given - left) ∷ left ∷ more)

  resumed at-the-moment kept kept-with-own-test again at-once : List Nat
  resumed            = with-numbers λ ns → let module D = C ns (unasked ns) in D.along D.best 0 parts (D.opened , 0)
  at-the-moment      = with-numbers λ ns → let module D = C ns (unasked ns) in D.along D.now 0 parts (D.opened , 0)
  kept               = with-numbers λ ns → let module D = C ns (unasked ns) in D.everything (D.add-all parts (D.opened , 0))
  kept-with-own-test = with-numbers λ ns → let module D = C ns (open-question ns) in D.everything (D.add-all parts (D.opened , 0))
  -- Every run starts from nothing, and numbers the single blocks too.
  again = from 0 parts
    where
    from : Nat → List Nat → List Nat
    from given []       = a-run given []
    from given (p ∷ ps) = a-run given (from (given + p) ps)
  at-once = a-run (sum parts) []

served : Char → Nat → List Nat → Request → String
served 'r' p parts (request j n as) = shown (resumed as (period-of p) parts)
served 'n' p parts (request j n as) = shown (at-the-moment as (period-of p) parts)
served 's' p parts (request j n as) = shown (kept as (period-of p) parts)
served 'o' p parts (request j n as) = shown (kept-with-own-test as (period-of p) parts)
served 'f' p parts (request j n as) = shown (again as (period-of p) parts)
served 'b' p parts (request j n as) = shown (at-once as (period-of p) parts)
served _   _ _     _                = "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) = by (numbers (suc (long cs)) cs)
  where
  whole : Maybe (Nat × (List Nat × Request)) → String
  whole nothing                  = "not a request\n"
  whole (just (p , (parts , q))) = served e p parts q
  asked : Nat → List Nat → Maybe (List Nat × List Nat) → Maybe (Nat × (List Nat × Request))
  asked p ns nothing            = nothing
  asked p ns (just (parts , ms)) = with-family (read ms)
    where
    with-family : Maybe Request → Maybe (Nat × (List Nat × Request))
    with-family nothing  = nothing
    with-family (just q) = just (p , (parts , q))
  by : Maybe (List Nat) → String
  by (just (p ∷ k ∷ ns)) = whole (asked p ns (parted k ns))
  by _                   = "not a request\n"

program : String → String
program input = every (lines (primStringToList input))
  where
  every : List (List Char) → String
  every []       = ""
  every (l ∷ ls) = line l & every ls
