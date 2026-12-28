{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32E, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   n    without tests, so CA31R's client with a first round of hints: 0, and then for the opened
--        client and after each part the best limits, how many solves were paid and how many are left
--   x    the same after all pairs were tested by position. The first number is how many have a proof.
--   w    the same with the tests by weight
--   p v  only the pairs that have a proof, by position and by weight
-- The numbers are the checkpoints (0: only between the rounds, k: also after every k solves), and
-- three lists, each with its length first: the parts, the hints as names one after the other, and
-- the weights, that of the last position first. Then comes the family as in CA31R.Program.
module CA32E.Program where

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
open import CA31P.Hints using (Hints)
open import CA31R.Tight using (three-first)
open import CA32E.Apart
open import CA32E.Ready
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

------------------------------------------------------------------------
period-of : Nat → Maybe Nat
period-of zero    = nothing
period-of (suc k) = just k

record Request : Set where
  constructor request
  field
    period         : Maybe Nat
    parts          : List Nat
    {positions}    : Nat
    {blocks}       : Nat
    hints          : Hints blocks
    weights        : Family Nat positions
    family         : Family (Block positions) blocks

private
  hints-of : (n : Nat) → List Nat → Maybe (Hints n)
  hints-of n []           = just []
  hints-of n (_ ∷ [])     = nothing
  hints-of n (a ∷ b ∷ ns) = name n (a ∷ []) then λ x _ → name n (b ∷ []) then λ y _ → more (x , y) (hints-of n ns)
    where
    more : _ → Maybe (Hints n) → Maybe (Hints n)
    more h nothing   = nothing
    more h (just hs) = just (h ∷ hs)

  -- Exactly one for each position
  weights-of : (j : Nat) → List Nat → Maybe (Family Nat j)
  weights-of zero    []       = just tt
  weights-of zero    (_ ∷ _)  = nothing
  weights-of (suc j) []       = nothing
  weights-of (suc j) (w ∷ ws) = more (weights-of j ws)
    where
    more : Maybe (Family Nat j) → Maybe (Family Nat (suc j))
    more nothing   = nothing
    more (just ws) = just (ws , w)

  counted-list : List Nat → Maybe (List Nat × List Nat)
  counted-list ns = a-number ns then parted

  read : List Nat → Maybe Request
  read ns = a-number ns then λ p ns → counted-list ns then λ parts ns → counted-list ns then λ hs ns → counted-list ns then λ ws ns →
            a-number ns then λ j ns → a-number ns then λ n ns → a-family j n ns then λ as ns → finished p parts (hints-of n hs) (weights-of j ws) as ns
    where
    finished : {j n : Nat} → Nat → List Nat → Maybe (Hints n) → Maybe (Family Nat j) → Family (Block j) n → List Nat → Maybe Request
    finished p parts (just hs) (just ws) as [] = just (request (period-of p) parts hs ws as)
    finished _ _     _         _         _  _  = nothing

long : {A : Set} → List A → Nat
long []       = 0
long (_ ∷ xs) = suc (long xs)

module _ {j n : Nat} (period : Maybe Nat) (parts : List Nat) (hs : Hints n) (as : Family (Block j) n) where

  -- `zeros` has a proof for each of its pairs.
  resumed : Hints n → List Nat
  resumed zeros = long zeros ∷ from (each tuples as)
    where
    from : Family Nat n → List Nat
    from ns = along 0 parts (P.start zeros , 0)
      where
      module P = Prepared joint tuples as ns hs three-first period

      pair-of : Limits → List Nat → List Nat
      pair-of (from-to l h) ns = l ∷ h ∷ ns

      along : Nat → List Nat → P.Account → List Nat
      along given ps w@(c , left) = pair-of (P.best c) ((given - left) ∷ left ∷ more ps)
        where
        more : List Nat → List Nat
        more []       = []
        more (p ∷ ps) = along (given + p) ps (P.add p w)

  proofs-of : Way j → Hints n
  proofs-of way = Zeros.proved way as (all-pairs n)

listed : {n : Nat} → Hints n → List Nat
listed zs = long zs ∷ flat zs
  where
  place : {n : Nat} → Var n → Nat
  place {suc n} (inl _) = 0
  place {suc n} (inr i) = suc (place i)

  flat : {n : Nat} → Hints n → List Nat
  flat []             = []
  flat ((a , b) ∷ zs) = place a ∷ place b ∷ flat zs

served : Char → Request → String
served 'n' (request p parts hs ws as) = shown (resumed p parts hs as [])
served 'x' (request p parts hs ws as) = shown (resumed p parts hs as (proofs-of p parts hs as by-position))
served 'w' (request p parts hs ws as) = shown (resumed p parts hs as (proofs-of p parts hs as (by-weight ws)))
served 'p' (request p parts hs ws as) = shown (listed (proofs-of p parts hs as by-position))
served 'v' (request p parts hs ws as) = shown (listed (proofs-of p parts hs as (by-weight ws)))
served _   _                           = "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) = by (numbers (suc (long cs)) cs)
  where
  answered : Maybe Request → String
  answered nothing  = "not a request\n"
  answered (just q) = served e q

  by : Maybe (List Nat) → String
  by nothing   = "not a request\n"
  by (just ns) = answered (read ns)

program : String → String
program input = every (lines (primStringToList input))
  where
  every : List (List Char) → String
  every []       = ""
  every (l ∷ ls) = line l & every ls
