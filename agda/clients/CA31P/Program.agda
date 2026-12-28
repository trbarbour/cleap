{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31P, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   s    CA30R's run, without hints: both limits, and how many pairs and triples were solved
--   h    the same with hints: the names are pairs, one after the other
--   o    the same with an order of blocks: the hints are its neighbours
--   k    as `h`, but the low and the high number of each pair at the end
--   p    as `o`, but only how many questions the hints are, so nothing is solved
-- The numbers are how many solves are allowed, how many blocks are named in the hints or in the
-- order, and their names. Then the family as in CA30R: the number of positions and of blocks, and
-- for each block how many names it has, the name at each position, how many conditions it has,
-- and each condition: 0 or 1 and a name for "is 0" or "is 1", 2 or 3 and two names for "equal"
-- or "different". Name 0 is the newest one, for blocks too. A name that isn't there is refused.
module CA31P.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA13H.Language using (Var ; Atom ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA21J.Tuples using (Selection)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each ; named)
open import CA30R.Ledger
open import CA30R.Program using (Request ; request ; shown)
open import CA30R.Spend using (State ; left ; ledger ; module Solve)
open import CA31P.Hints
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Nat using (_-_)
open import Agda.Builtin.String using (String ; primStringToList)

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

  names-of : (w k : Nat) → List Nat → Maybe (List (Var w) × List Nat)
  names-of w zero    ns = just ([] , ns)
  names-of w (suc k) ns = name w ns then λ x ns → names-of w k ns then λ xs ns → just (x ∷ xs , ns)

  finished : Request → List Nat → Maybe Request
  finished q []      = just q
  finished q (_ ∷ _) = nothing

  read : List Nat → Maybe Request
  read ns = a-number ns then λ j ns → a-number ns then λ n ns → a-family j n ns then λ as ns → finished (request j n as) ns

long : {A : Set} → List A → Nat
long []       = 0
long (_ ∷ xs) = suc (long xs)

two-by-two : {A : Set} → List A → Maybe (List (A × A))
two-by-two []           = just []
two-by-two (_ ∷ [])     = nothing
two-by-two (a ∷ b ∷ xs) = more (two-by-two xs)
  where
  more : Maybe (List (_ × _)) → Maybe (List (_ × _))
  more nothing   = nothing
  more (just ps) = just ((a , b) ∷ ps)

module _ {j n : Nat} (as : Family (Block j) n) (allowed : Nat) where

  private
    module S (ns : Family Nat n) = Solve joint tuples as ns
    module H (ns : Family Nat n) = Hinted joint tuples as ns

    told : {ns : Family Nat n} → S.Run ns → List Nat
    told (Solve.run-of s (from-to l h)) = l ∷ h ∷ (allowed - left s) ∷ []

    flat : {A : Set} → (A → List Nat) → List A → List Nat
    flat f []       = []
    flat f (x ∷ xs) = f x ++ flat f xs

    cells : {ns : Family Nat n} → S.Run ns → List Nat
    cells (Solve.run-of s _) = by (ledger s)
      where
      by : Ledger n → List Nat
      by t = flat (λ a → flat (λ b → low (look t a b) ∷ high (look t a b) ∷ []) (named n)) (named n)

    with-numbers : (Family Nat n → List Nat) → List Nat
    with-numbers f = f (each tuples as)

  plain : List Nat
  plain = with-numbers λ ns → told {ns} (S.run ns allowed)

  with-hints pairs-with-hints : Hints n → List Nat
  with-hints       hs = with-numbers λ ns → told {ns} (H.hinted ns hs allowed)
  pairs-with-hints hs = with-numbers λ ns → cells {ns} (H.hinted ns hs allowed)

if-pairs : {n : Nat} → List (Var n) → (Hints n → List Nat) → String
if-pairs xs f = by (two-by-two xs)
  where
  by : Maybe (Hints _) → String
  by nothing   = "not a request\n"
  by (just hs) = shown (f hs)

served : Char → Nat → (q : Request) → List (Var (Request.blocks q)) → String
served 's' allowed (request j n as) xs = shown (plain as allowed)
served 'h' allowed (request j n as) xs = if-pairs xs (with-hints as allowed)
served 'o' allowed (request j n as) xs = shown (with-hints as allowed (adjacent xs))
served 'k' allowed (request j n as) xs = if-pairs xs (pairs-with-hints as allowed)
served 'p' allowed (request j n as) xs = shown (long (asked-first (adjacent xs)) ∷ [])
served _   _       _                xs = "not a request\n"

-- The names of blocks are read when the family is known.
split : Nat → List Nat → List Nat × List Nat
split zero    ns       = [] , ns
split (suc k) []       = [] , []
split (suc k) (n ∷ ns) = by (split k ns)
  where
  by : List Nat × List Nat → List Nat × List Nat
  by (xs , ys) = n ∷ xs , ys

line : List Char → String
line []       = ""
line (e ∷ cs) = by (numbers (suc (long cs)) cs)
  where
  with-names : Nat → (q : Request) → Maybe (List (Var (Request.blocks q)) × List Nat) → String
  with-names allowed q (just (xs , [])) = served e allowed q xs
  with-names allowed q _                = "not a request\n"
  ask : Nat → Nat → List Nat → Maybe Request → String
  ask allowed k xs nothing  = "not a request\n"
  ask allowed k xs (just q) = with-names allowed q (names-of (Request.blocks q) k xs)
  cut : Nat → Nat → List Nat × List Nat → String
  cut allowed k (xs , ns) = ask allowed k xs (read ns)
  by : Maybe (List Nat) → String
  by (just (allowed ∷ k ∷ ns)) = cut allowed k (split k ns)
  by _                         = "not a request\n"

program : String → String
program input = every (lines (primStringToList input))
  where
  every : List (List Char) → String
  every []       = ""
  every (l ∷ ls) = line l & every ls
