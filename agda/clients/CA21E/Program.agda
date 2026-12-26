{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21E, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   c    the three numbers by `CA21E.Fates.count`
--   t    the control: the same numbers, from a list of all completions
-- fuel, how many keys are requested, the keys, how many are decided, each with its key and
-- 0 or 1, and the tree in prefix form: 0 for an answer, 1 for a failure, and 2, a key and
-- the two sides for a draw.
module CA21E.Program where

open import Kics.Base
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice)
open import CA14C.Program using (Keys)
open import CA12D.Program using (lines)
open import CA19B.Table using (completions)
open import CA20C.Ends using (Kind ; End ; ends)
open import CA21E.Fates
open import Asking using (number)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat ; primStringAppend)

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
  parsed (suc d) (0 ∷ ns)     = just (ret 7 , ns)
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

-- The control: one step for each completion of each end
listed : {A : Set} (m : Nat) → Keys m → Decisions → List (End A) → Fates
listed m ws δ []             = none
listed {A} m ws δ ((r , k) ∷ es) = go (completions m ws δ r)
  where
  go : List _ → Fates
  go []       = listed m ws δ es
  go (_ ∷ ρs) = add k 1 (go ρs)

served : Char → Request → Maybe Fates
served 'c' (request f m ws δ t) = just (count m ws f δ t)
served 't' (request f m ws δ t) = just (listed m ws δ (ends f δ t))
served _   _                    = nothing

shown : Maybe Fates → String
shown (just (fates a b c)) = primShowNat a & " " & primShowNat b & " " & primShowNat c & "\n"
shown nothing              = "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) with numbers (suc (length cs)) cs
  where
  length : List Char → Nat
  length []       = 0
  length (_ ∷ cs) = suc (length cs)
... | nothing = shown nothing
... | just ns with read ns
...   | nothing = shown nothing
...   | just q  = shown (served e q)

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []       = ""
  each (l ∷ ls) = line l & each ls
