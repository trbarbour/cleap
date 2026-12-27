{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28H, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers. The k-th
-- success by the four selections of `CA28H.Factors.chosen`, each from the start:
--   o    neither part replaced: CA25F's way
--   c    the first counts by the index
--   m    the positions marked beforehand
--   b    both
-- What they have in common, and what the index costs:
--   e    only the ends of the search, and how many of them are successes
--   i    the same, and the number of open requested keys by the index
-- and
--   p    CA23P's selection, for requests in the order of the paths
--   x    wrong on purpose: `c`, dropping a power for every drawn key
--   y    wrong on purpose: `m`, without closing a key after its first position
-- The numbers are k, fuel, how many keys are requested, the keys, how many are decided, each with
-- its key and 0 or 1, and the tree in prefix form: 0 and a number for an answer, 1 for a failure,
-- and 2, a key and the two sides for a draw.
module CA28H.Program where

open import Kics.Base
open import Kics.Runtime using (Tree ; Decisions ; ret ; fail ; choice)
open import CA12D.Program using (lines)
open import CA14C.Program using (Keys)
open import CA20C.Ends using (End ; won ; lost ; halted ; ends)
open import CA22G.Exact using (mapped)
open import CA22G.Success using (ladder)
open import CA22H.Index using (count ; start)
open import CA23P.Select using () renaming (selected to path-selected)
open import CA25F.Exact using (unnumbered)
open import CA25F.Program using (_&_ ; numbers ; bit ; shown) renaming (key to key-at)
open import CA28H.Controls using (by-draws ; by-undecided)
open import CA28H.Factors using (chosen ; scanned ; indexed)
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

served : Char → Request → String
served 'o' (request k f m ws δ t) = shown m (chosen scanned scanned m ws f δ t k)
served 'c' (request k f m ws δ t) = shown m (chosen indexed scanned m ws f δ t k)
served 'm' (request k f m ws δ t) = shown m (chosen scanned indexed m ws f δ t k)
served 'b' (request k f m ws δ t) = shown m (chosen indexed indexed m ws f δ t k)
served 'e' (request k f m ws δ t) = primShowNat (won-number (ends f δ t)) & "\n"
served 'i' (request k f m ws δ t) = primShowNat (won-number (ends f δ t)) & " " & primShowNat (count (start m ws δ)) & "\n"
served 'p' (request k f m ws δ t) = shown m (mapped unnumbered (path-selected m ws f δ t k))
served 'x' (request k f m ws δ t) = shown m (by-draws m ws f δ (ladder (count (start m ws δ))) t k)
served 'y' (request k f m ws δ t) = shown m (by-undecided m ws f δ t k)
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
