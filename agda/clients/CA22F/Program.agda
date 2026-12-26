{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22F, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   o    are the successful rows in order, by `CA22F.Span.ordered?`
--   l    the control: make the list of these rows and compare each one with the next
--   n    wrong on purpose: only ends that stand side by side are compared
--   f    wrong on purpose: only the first row of each end is compared
-- fuel, how many keys are requested, the keys, how many are decided, each with its key and 0 or
-- 1, and the tree in prefix form: 0 and a number for an answer, 1 for a failure, and 2, a key
-- and the two sides for a draw.
module CA22F.Program where

open import Kics.Base
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice)
open import CA14C.Program using (Keys)
open import CA12D.Program using (lines)
open import CA20C.Ends using (ends)
open import CA22F.Span using (ordered?)
open import CA22F.Exact using (successful)
open import CA22F.Controls using (climbs ; side-by-side ; first-rows)
open import Asking using (number)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primStringAppend)

infixr 5 _&_
_&_ : String → String → String
_&_ = primStringAppend

-- The first argument bounds the length.
numbers : Nat → List Char → Maybe (List Nat)
numbers zero    _          = nothing
numbers (suc k) []         = just []
numbers (suc k) (' ' ∷ cs) with number cs
... | nothing         = nothing
... | just (n , rest) with numbers k rest
...   | nothing = nothing
...   | just ns = just (n ∷ ns)
numbers (suc k) (_ ∷ _)    = nothing

key : Nat → ID
key zero    = []
key (suc n) = true ∷ key n

bit : Nat → Bool
bit zero    = false
bit (suc _) = true

record Request : Set where
  constructor request
  field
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
  ... | just (ks , r) = just ((key n , ks) , r)

  decisions : Nat → List Nat → Maybe (Decisions × List Nat)
  decisions zero    ns           = just ([] , ns)
  decisions (suc p) (n ∷ b ∷ ns) with decisions p ns
  ... | nothing       = nothing
  ... | just (δ , r) = just ((key n , bit b) ∷ δ , r)
  decisions (suc p) _            = nothing

  -- The first argument bounds the depth.
  parsed : Nat → List Nat → Maybe (Tree Nat × List Nat)
  parsed (suc d) (0 ∷ v ∷ ns) = just (ret v , ns)
  parsed (suc d) (1 ∷ ns)     = just (fail , ns)
  parsed (suc d) (2 ∷ n ∷ ns) with parsed d ns
  ... | nothing = nothing
  ... | just (l , r) with parsed d r
  ...   | nothing        = nothing
  ...   | just (l′ , r′) = just (choice (key n) l l′ , r′)
  parsed _       _            = nothing

  whole : (f m : Nat) → List Nat → Maybe Request
  whole f m ns with wanted m ns
  ... | nothing             = nothing
  ... | just (_ , [])       = nothing
  ... | just (ks , p ∷ r) with decisions p r
  ...   | nothing         = nothing
  ...   | just (δ , r′) with parsed (suc (length r′)) r′
    where
    length : List Nat → Nat
    length []       = 0
    length (_ ∷ ns) = suc (length ns)
  ...     | just (t , []) = just (request f m ks δ t)
  ...     | _             = nothing

  read : List Nat → Maybe Request
  read (f ∷ m ∷ ns) = whole f m ns
  read _            = nothing

shown : Bool → String
shown true  = "in order\n"
shown false = "out of order\n"

served : Char → Request → String
served 'o' (request f m ws δ t) = shown (ordered? m ws f δ t)
served 'l' (request f m ws δ t) = shown (climbs m (successful m ws δ (ends f δ t)))
served 'n' (request f m ws δ t) = shown (side-by-side m ws δ (ends f δ t))
served 'f' (request f m ws δ t) = shown (first-rows m ws δ (ends f δ t))
served _   _                    = "not a request\n"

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
