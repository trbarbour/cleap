{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22H, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   u    how each path ends and how many requested keys it leaves open, with the index
--   r    the control: CA20C's `ends`, and CA18D's `need` for each of them
--   x    wrong on purpose: the two sides of a split share one index
-- how many digits all keys begin with, fuel, how many keys are requested, the keys, how many
-- are decided, each with its key and 0 or 1, and the tree in prefix form: 0 and a number for
-- an answer, 1 for a failure, and 2, a key and the two sides for a draw. A key is written in
-- base two after the common digits. The program prints w and the result, l or h for each end,
-- and the number of open keys.
module CA22H.Program where

open import Kics.Base
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice)
open import CA14C.Program using (Keys)
open import CA12D.Program using (lines)
open import CA20C.Ends using (Kind ; won ; lost ; halted ; ends)
open import CA22H.Index using (start ; left-open)
open import CA22H.Exact using (along)
open import CA22H.Controls using (leaking)
open import Asking using (number)
open import Agda.Builtin.Nat using (div-helper ; mod-helper)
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

bit : Nat → Bool
bit zero    = false
bit (suc _) = true

-- The digits of the number, the lowest first and none for 0, after `pad` digits that all keys
-- share. The first argument bounds their number.
digits : Nat → Nat → ID
digits (suc b) n@(suc _) = bit (mod-helper 0 1 n 1) ∷ digits b (div-helper 0 1 n 1)
digits _       _         = []

key : Nat → Nat → ID
key zero    n = digits n n
key (suc p) n = true ∷ key p n

record Request : Set where
  constructor request
  field
    fuel  : Nat
    width : Nat
    keys  : Keys width
    given : Decisions
    plan  : Tree Nat

private
  wanted : (pad m : Nat) → List Nat → Maybe (Keys m × List Nat)
  wanted pad zero    ns       = just (tt , ns)
  wanted pad (suc m) []       = nothing
  wanted pad (suc m) (n ∷ ns) with wanted pad m ns
  ... | nothing        = nothing
  ... | just (ks , r) = just ((key pad n , ks) , r)

  decisions : (pad p : Nat) → List Nat → Maybe (Decisions × List Nat)
  decisions pad zero    ns           = just ([] , ns)
  decisions pad (suc p) (n ∷ b ∷ ns) with decisions pad p ns
  ... | nothing       = nothing
  ... | just (δ , r) = just ((key pad n , bit b) ∷ δ , r)
  decisions pad (suc p) _            = nothing

  -- The first argument bounds the depth.
  parsed : (pad d : Nat) → List Nat → Maybe (Tree Nat × List Nat)
  parsed pad (suc d) (0 ∷ v ∷ ns) = just (ret v , ns)
  parsed pad (suc d) (1 ∷ ns)     = just (fail , ns)
  parsed pad (suc d) (2 ∷ n ∷ ns) with parsed pad d ns
  ... | nothing = nothing
  ... | just (l , r) with parsed pad d r
  ...   | nothing        = nothing
  ...   | just (l′ , r′) = just (choice (key pad n) l l′ , r′)
  parsed _   _       _            = nothing

  whole : (pad f m : Nat) → List Nat → Maybe Request
  whole pad f m ns with wanted pad m ns
  ... | nothing             = nothing
  ... | just (_ , [])       = nothing
  ... | just (ks , p ∷ r) with decisions pad p r
  ...   | nothing         = nothing
  ...   | just (δ , r′) with parsed pad (suc (length r′)) r′
    where
    length : List Nat → Nat
    length []       = 0
    length (_ ∷ ns) = suc (length ns)
  ...     | just (t , []) = just (request f m ks δ t)
  ...     | _             = nothing

  read : List Nat → Maybe Request
  read (pad ∷ f ∷ m ∷ ns) = whole pad f m ns
  read _                  = nothing

ends-shown : List (Kind Nat × Nat) → String
ends-shown []             = "\n"
ends-shown ((k , n) ∷ es) = " " & kind k & ":" & primShowNat n & ends-shown es
  where
  kind : Kind Nat → String
  kind (won v) = "w" & primShowNat v
  kind lost    = "l"
  kind halted  = "h"

served : Char → Request → String
served 'u' (request f m ws δ t) = ends-shown (left-open f δ (start m ws δ) t)
served 'r' (request f m ws δ t) = ends-shown (along δ (ends f δ t) m ws)
served 'x' (request f m ws δ t) = ends-shown (fst (leaking f δ (start m ws δ) t))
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
