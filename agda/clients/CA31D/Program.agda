{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31D, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   b    CA30R's two limits, and how many pairs and triples it solved
--   m    the limits of this step, how many CA30R's way solved, and how many triples came after it
--   t    both limits of this step for each allowance from 0 to the given one
--   e    the limits when all pairs and then all triples are solved, and the order of the plan
-- The numbers are as in CA30R.Program: how many solves are allowed (`e` takes no notice), the
-- number of positions and the number of blocks. Then for each block how many names it has, the
-- name at each position, how many conditions it has, and each condition: 0 or 1 and a name for
-- "is 0" or "is 1", 2 or 3 and two names for "equal" or "different". Name 0 is the newest one.
module CA31D.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA13H.Language using (Var ; Atom ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA21J.Tuples using (Selection)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each ; everyone ; between ; named)
open import CA30E.Plan using (Plan ; in-order)
open import CA30R.Ledger
open import CA30R.Spend using (Question ; triple ; left ; pairs-of ; module Solve)
open import CA31D.Two using (two-limits ; module Both)
import CA31D.Two as Tighter
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Nat using (_-_)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

record Request : Set where
  constructor request
  field
    positions blocks : Nat
    family : Family (Block positions) blocks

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

  finished : Request → List Nat → Maybe Request
  finished q []      = just q
  finished q (_ ∷ _) = nothing

  read : List Nat → Maybe Request
  read ns = a-number ns then λ j ns → a-number ns then λ n ns → a-family j n ns then λ as ns → finished (request j n as) ns

shown : List Nat → String
shown []       = "\n"
shown (n ∷ []) = primShowNat n & "\n"
shown (n ∷ ns) = primShowNat n & " " & shown ns

module _ {j n : Nat} (as : Family (Block j) n) where

  before : Nat → List Nat
  before allowed = by (each tuples as)
    where
    by : Family Nat n → List Nat
    by ns = told (Solve.run joint tuples as ns allowed)
      where
      told : Solve.Run joint tuples as ns → List Nat
      told (Solve.run-of s (from-to l h)) = l ∷ h ∷ (allowed - left s) ∷ []

  now-with : Nat → List Nat
  now-with allowed = by (each tuples as)
    where
    by : Family Nat n → List Nat
    by ns = told (Both.solve joint tuples as ns allowed)
      where
      told : Both.Result joint tuples as ns → List Nat
      told (Both.result u (Solve.run-of s (from-to l h))) = l ∷ h ∷ (allowed - u) ∷ (u - left s) ∷ []

  every-allowance : Nat → List Nat
  every-allowance zero    = both-of (Tighter.Blocks.tighter 0 as)
    where
    both-of : Limits → List Nat
    both-of (from-to l h) = l ∷ h ∷ []
  every-allowance (suc k) = every-allowance k ++ both-of (Tighter.Blocks.tighter (suc k) as)
    where
    both-of : Limits → List Nat
    both-of (from-to l h) = l ∷ h ∷ []

  -- All that there is to know, to compare with
  everything : List Nat
  everything = by (each tuples as)
    where
    by : Family Nat n → List Nat
    by ns = with-pairs (all-solved (pairs-of (between (λ _ _ → 0) (named n))) (fresh ns))
      where
      all-solved : List (Question n) → Ledger n → Ledger n
      all-solved []       t = t
      all-solved (q ∷ qs) t = all-solved qs (Solve.solved joint tuples as ns t q)
      triples : {m : Nat} → Family (Var n) m → List (Question n)
      triples {zero}  _        = []
      triples {suc m} (ps , x) = with-later ps
        where
        with-both : {m : Nat} → Var n → Family (Var n) m → List (Question n) → List (Question n)
        with-both {zero}  b _        qs = qs
        with-both {suc m} b (ps , a) qs = triple a b x ∷ with-both b ps qs
        with-later : {m : Nat} → Family (Var n) m → List (Question n)
        with-later {zero}  _        = triples ps
        with-later {suc m} (ps , b) = with-both b ps (with-later ps)
      number-of : {n : Nat} → Var n → Nat
      number-of {suc n} (inl _) = 0
      number-of {suc n} (inr i) = suc (number-of i)
      names : {m : Nat} → Family (Var n) m → List Nat → List Nat
      names {zero}  _        ns = ns
      names {suc m} (ps , x) ns = names ps (number-of x ∷ ns)
      with-plan : Ledger n → Plan 0 n → List Nat
      with-plan t P = told (two-limits ns (all-solved (triples (in-order P (everyone n))) t) P)
        where
        told : Limits → List Nat
        told (from-to l h) = l ∷ h ∷ names (in-order P (everyone n)) []
      with-pairs : Ledger n → List Nat
      with-pairs t = with-plan t (planned t)

served : Char → Nat → Request → String
served 'b' allowed (request j n as) = shown (before as allowed)
served 'm' allowed (request j n as) = shown (now-with as allowed)
served 't' allowed (request j n as) = shown (every-allowance as allowed)
served 'e' allowed (request j n as) = shown (everything as)
served _   _       _                = "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) = by (numbers (suc (length cs)) cs)
  where
  length : List Char → Nat
  length []       = 0
  length (_ ∷ cs) = suc (length cs)
  ask : Nat → Maybe Request → String
  ask allowed nothing  = "not a request\n"
  ask allowed (just q) = served e allowed q
  by : Maybe (List Nat) → String
  by (just (allowed ∷ ns)) = ask allowed (read ns)
  by _                     = "not a request\n"

program : String → String
program input = every (lines (primStringToList input))
  where
  every : List (List Char) → String
  every []       = ""
  every (l ∷ ls) = line l & every ls
