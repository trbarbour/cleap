{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26E, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   n    CA19B's first conditions, the conditions here, the keys compared here, and the price
--   r    the rows by the links, one word of bits each
--   o    the rows by CA19B's first conditions
--   x    wrong on purpose: the rows without a condition for repeated keys
--   s    whether any row is left, by the links, without listing
--   t    the same by CA19B's first conditions
-- The numbers are read as in CA23F's program: how many keys are decided, each with its key and 0
-- or 1, how many positions, their keys, how many guards, and the guards.
module CA26E.Program where

open import Kics.Base
open import Kics.Runtime using (Decisions)
open import CA12D.Program using (lines)
open import CA14C.Program using (Keys ; Bits ; Guards)
open import CA15A.Solve using (store ; by-store)
open import CA15C.Finite using (size)
open import CA18D.Word using (need)
open import CA26E.Pairs using (told ; told-bits ; solved-by-pairs)
open import CA23F.Program using (Reader ; one ; word ; several ; decision ; guard ; numbers ; _>>=_)
open import CA26E.Linked
open import Asking using (_&_)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

record Request : Set where
  constructor request
  field
    given  : Decisions
    width  : Nat
    keys   : Keys width
    guards : Guards width

whole : List Nat → Maybe Request
whole ns = one ns >>= λ (k , ns) → several decision k ns >>= λ (δ , ns) → one ns >>= λ (n , ns) → word n ns >>= λ (ks , ns) →
  one ns >>= λ (g , ns) → several (guard n) g ns >>= λ (gs , ns) → done ns (request δ n ks gs)
  where
  done : List Nat → Request → Maybe Request
  done []      r = just r
  done (_ ∷ _) r = nothing

row-shown : (n : Nat) → Bits n → String
row-shown zero    _       = " "
row-shown (suc n) (b , ρ) = digit b & row-shown n ρ
  where
  digit : Bool → String
  digit true  = "1"
  digit false = "0"

rows-shown : (n : Nat) → List (Bits n) → String
rows-shown n []       = "\n"
rows-shown n (ρ ∷ ρs) = row-shown n ρ & rows-shown n ρs

possible : {A : Set} → Maybe A → String
possible (just _) = "possible\n"
possible nothing  = "impossible\n"

served : Char → Request → String
served 'n' (request δ n ks gs) = primShowNat (size (told n δ ks)) & " " & primShowNat (size (linked n δ ks)) & " " & primShowNat (compared n δ ks) & " " & primShowNat (need n δ ks) & "\n"
served 'r' (request δ n ks gs) = rows-shown n (solved-by-links n δ ks gs)
served 'o' (request δ n ks gs) = rows-shown n (solved-by-pairs n δ ks gs)
served 'x' (request δ n ks gs) = rows-shown n (by-store n (told-bits n δ ks ++ gs))
served 's' (request δ n ks gs) = possible (store n (linked n δ ks ++ gs))
served 't' (request δ n ks gs) = possible (store n (told n δ ks ++ gs))
served _   _                   = "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) = answer (numbers (suc (length cs)) cs >>= whole)
  where
  length : List Char → Nat
  length []       = 0
  length (_ ∷ cs) = suc (length cs)
  answer : Maybe Request → String
  answer (just r) = served e r
  answer nothing  = "not a request\n"

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []       = ""
  each (l ∷ ls) = line l & each ls
