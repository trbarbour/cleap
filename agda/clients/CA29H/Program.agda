{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29H, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers. The k-th
-- success, each time from the start:
--   h    CA28H's selection with the index and the marks
--   f    this step's selection without a bound
--   s    only the additions stop early
--   c    only the numbers are capped
--   b    both
-- What they have in common:
--   e    only the ends of the search, and how many of them are successes
-- The powers of two that a selection makes:
--   n    in full
--   w    capped at k + 1
-- and
--   x    wrong on purpose: capped at k
--   y    wrong on purpose: the first side is taken as soon as its rows reach k
-- The numbers are k, fuel, how many keys are requested, the keys, how many are decided, each with
-- its key and 0 or 1, and the tree in prefix form: 0 and a number for an answer, 1 for a failure,
-- and 2, a key and the two sides for a draw.
module CA29H.Program where

open import Kics.Base
open import Kics.Runtime using (Tree ; Decisions ; ret ; fail ; choice)
open import CA12D.Program using (lines)
open import CA14C.Program using (Keys)
open import CA20C.Ends using (End ; won ; lost ; halted ; ends)
open import CA22H.Index using (count ; start)
open import CA25F.Program using (_&_ ; numbers ; bit ; shown) renaming (key to key-at)
open import CA28H.Factors using (chosen ; indexed)
open import CA29H.Bounded
open import CA29H.Controls using (capped-at-rank ; stopped-early)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primShowNat ; primStringToList)

record Request : Set where
  constructor request
  field
    place : Nat
    fuel  : Nat
    width : Nat
    keys  : Keys width
    given : Decisions
    plan  : Tree Nat

private
  wanted : (m : Nat) → List Nat → Maybe (Keys m × List Nat)
  wanted zero    ns       = just (tt , ns)
  wanted (suc m) []       = nothing
  wanted (suc m) (n ∷ ns) with wanted m ns
  ... | nothing        = nothing
  ... | just (ks , r) = just ((key-at n , ks) , r)

  decisions : Nat → List Nat → Maybe (Decisions × List Nat)
  decisions zero    ns           = just ([] , ns)
  decisions (suc p) (n ∷ b ∷ ns) with decisions p ns
  ... | nothing       = nothing
  ... | just (δ , r) = just ((key-at n , bit b) ∷ δ , r)
  decisions (suc p) _            = nothing

  -- The first argument bounds the depth.
  parsed : Nat → List Nat → Maybe (Tree Nat × List Nat)
  parsed (suc d) (0 ∷ v ∷ ns) = just (ret v , ns)
  parsed (suc d) (1 ∷ ns)     = just (fail , ns)
  parsed (suc d) (2 ∷ n ∷ ns) with parsed d ns
  ... | nothing = nothing
  ... | just (l , r) with parsed d r
  ...   | nothing        = nothing
  ...   | just (l′ , r′) = just (choice (key-at n) l l′ , r′)
  parsed _       _            = nothing

  whole : (k f m : Nat) → List Nat → Maybe Request
  whole k f m ns with wanted m ns
  ... | nothing             = nothing
  ... | just (_ , [])       = nothing
  ... | just (ks , p ∷ r) with decisions p r
  ...   | nothing         = nothing
  ...   | just (δ , r′) with parsed (suc (length r′)) r′
    where
    length : List Nat → Nat
    length []       = 0
    length (_ ∷ ns) = suc (length ns)
  ...     | just (t , []) = just (request k f m ks δ t)
  ...     | _             = nothing

  read : List Nat → Maybe Request
  read (k ∷ f ∷ m ∷ ns) = whole k f m ns
  read _                    = nothing

won-number : List (End Nat) → Nat
won-number []                  = 0
won-number ((_ , won _) ∷ es)  = suc (won-number es)
won-number ((_ , lost) ∷ es)   = won-number es
won-number ((_ , halted) ∷ es) = won-number es

listed : List Nat → String
listed []       = "\n"
listed (n ∷ []) = primShowNat n & "\n"
listed (n ∷ ns) = primShowNat n & " " & listed ns

served : Char → Request → String
served 'h' (request k f m ws δ t) = shown m (chosen indexed indexed m ws f δ t k)
served 'f' (request k f m ws δ t) = shown m (one-shot exact exact m ws f δ t k)
served 's' (request k f m ws δ t) = shown m (one-shot exact bounded m ws f δ t k)
served 'c' (request k f m ws δ t) = shown m (one-shot bounded exact m ws f δ t k)
served 'b' (request k f m ws δ t) = shown m (one-shot bounded bounded m ws f δ t k)
served 'e' (request k f m ws δ t) = primShowNat (won-number (ends f δ t)) & "\n"
served 'n' (request k f m ws δ t) = listed (powers exact k (count (start m ws δ)))
served 'w' (request k f m ws δ t) = listed (powers bounded k (count (start m ws δ)))
served 'x' (request k f m ws δ t) = shown m (capped-at-rank m ws f δ t k)
served 'y' (request k f m ws δ t) = shown m (stopped-early m ws f δ t k)
served _   _                      = "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) with numbers (suc (length cs)) cs
  where
  length : List Char → Nat
  length []       = 0
  length (_ ∷ cs) = suc (length cs)
... | nothing = "not a request\n"
... | just ns with read ns
...   | nothing = "not a request\n"
...   | just q  = served e q

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []       = ""
  each (l ∷ ls) = line l & each ls
