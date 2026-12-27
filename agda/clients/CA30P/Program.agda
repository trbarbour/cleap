{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30P, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers. The k-th
-- success, each time from the start:
--   p    CA25F's own selection
--   q    CA28H's own, with its index and its marks
--   l    the copy of CA25F's, and the first number says which of the twelve
--   m    the copy of CA28H's, the same
-- The twelve are numbered 6 · sharing + 2 · adding + numbers. Sharing is 0 for twice and 1 for once.
-- Adding is 0 for whole, 1 for walked and 2 for stopped. Numbers is 0 for exact and 1 for capped.
-- And
--   e    how many ends of the search are successes
--   n    after the number of a selection: the largest number of rows of a path, and that of the
--        first side of the first key
--   t    wrong on purpose: the second side is what isn't on the first
--   u    wrong on purpose: a number equal to the size of the first side is taken to be on it
-- The numbers are k, fuel, how many keys are requested, the keys, how many are decided, each with
-- its key and 0 or 1, and the tree in prefix form: 0 and a number for an answer, 1 for a failure,
-- and 2, a key and the two sides for a draw.
module CA30P.Program where

open import Kics.Base
open import Agda.Builtin.Nat using (_<_)
open import Kics.Runtime using (Tree ; Decisions ; ret ; fail ; choice)
open import CA12D.Program using (lines)
open import CA14C.Program using (Keys)
open import CA20C.Ends using (End ; won ; lost ; halted ; ends)
open import CA22G.Success using (top)
open import CA25F.Program using (_&_ ; numbers ; bit ; shown) renaming (key to key-at)
open import CA25F.Select using (Path ; total ; kept ; selected)
open import CA28H.Factors using (chosen ; indexed)
open import CA29H.Bounded using (Way ; exact ; bounded)
open import CA30P.Controls using (parted ; tied)
open import CA30P.Shared
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primShowNat ; primStringToList)

record Kind : Set where
  constructor kind
  field
    sharing : Sharing
    adding  : Adding
    sizes   : Way

kind-at : Nat → Maybe Kind
kind-at 0  = just (kind twice whole exact)
kind-at 1  = just (kind twice whole bounded)
kind-at 2  = just (kind twice walked exact)
kind-at 3  = just (kind twice walked bounded)
kind-at 4  = just (kind twice stopped exact)
kind-at 5  = just (kind twice stopped bounded)
kind-at 6  = just (kind once whole exact)
kind-at 7  = just (kind once whole bounded)
kind-at 8  = just (kind once walked exact)
kind-at 9  = just (kind once walked bounded)
kind-at 10 = just (kind once stopped exact)
kind-at 11 = just (kind once stopped bounded)
kind-at _  = nothing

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

  request-of : (k f m : Nat) → List Nat → Maybe Request
  request-of k f m ns with wanted m ns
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
  read (k ∷ f ∷ m ∷ ns) = request-of k f m ns
  read _                    = nothing

won-number : List (End Nat) → Nat
won-number []                  = 0
won-number ((_ , won _) ∷ es)  = suc (won-number es)
won-number ((_ , lost) ∷ es)   = won-number es
won-number ((_ , halted) ∷ es) = won-number es

larger : Nat → Nat → Nat
larger a b with a < b
... | true  = b
... | false = a

largest : {A : Set} → List (Path A) → Nat
largest []                  = 0
largest ((_ , _ , ss) ∷ cs) = larger (top ss) (largest cs)

sizes : (m : Nat) → Keys m → List (Path Nat) → String
sizes zero    _       cs = primShowNat (largest cs) & "\n"
sizes (suc m) (i , _) cs = primShowNat (largest cs) & " " & primShowNat (total (kept i false cs)) & "\n"

plain : Char → Request → Maybe String
plain 'p' (request k f m ws δ t) = just (shown m (selected m ws f δ t k))
plain 'q' (request k f m ws δ t) = just (shown m (chosen indexed indexed m ws f δ t k))
plain 'e' (request k f m ws δ t) = just (primShowNat (won-number (ends f δ t)) & "\n")
plain 't' (request k f m ws δ t) = just (shown m (parted m ws f δ t k))
plain 'u' (request k f m ws δ t) = just (shown m (tied m ws f δ t k))
plain _   _                      = nothing

of-kind : Char → Kind → Request → Maybe String
of-kind 'l' (kind s a n) (request k f m ws δ t) = just (shown m (by-lookup s a n m ws f δ t k))
of-kind 'm' (kind s a n) (request k f m ws δ t) = just (shown m (by-marks s a n m ws f δ t k))
of-kind 'n' (kind _ _ n) (request k f m ws δ t) = just (sizes m ws (paths-of n k m ws δ (ends f δ t)))
of-kind _   _            _                      = nothing

-- `l`, `m` and `n` have the number of a selection first.
served : Char → List Nat → Maybe String
served-kind : Char → Maybe Kind → Maybe Request → Maybe String
served-plain : Char → Maybe Request → Maybe String
served 'l' (c ∷ ns) = served-kind 'l' (kind-at c) (read ns)
served 'm' (c ∷ ns) = served-kind 'm' (kind-at c) (read ns)
served 'n' (c ∷ ns) = served-kind 'n' (kind-at c) (read ns)
served e   ns       = served-plain e (read ns)
served-kind e (just c) (just q) = of-kind e c q
served-kind _ _        _        = nothing
served-plain e (just q) = plain e q
served-plain _ nothing  = nothing

line : List Char → String
line []       = ""
line (e ∷ cs) = answer (numbers (suc (length cs)) cs)
  where
  length : List Char → Nat
  length []       = 0
  length (_ ∷ cs) = suc (length cs)
  said : Maybe String → String
  said nothing  = "not a request\n"
  said (just s) = s
  answer : Maybe (List Nat) → String
  answer nothing   = "not a request\n"
  answer (just ns) = said (served e ns)

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []       = ""
  each (l ∷ ls) = line l & each ls
