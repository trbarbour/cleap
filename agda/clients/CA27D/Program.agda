{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27D, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   i    the index after each prefix: for each name of the block, its bit, its first position, or -
--   n    the conditions of all pairs, which CA19B told before CA28A, and here: conditions, writes, steps along names by the questions and by
--        the writes, nodes made, nodes kept, bits kept
--   r    the rows by the index, one word of bits each
--   o    the rows by CA19B's conditions
--   x    wrong on purpose: the rows by an index without the decisions
--   s    whether any row is left, by the index, without listing
--   t    the same by the conditions of all pairs
--   u    the same by CA19B's conditions
--   a    how many conditions the index gives, and nothing else
--   b    the same for all pairs
--   d    the same for CA19B's
-- The numbers: how many keys are decided, each with its name and 0 or 1, how many positions, their
-- names, how many guards, and the guards as in CA23F's program. A name is read in binary.
module CA27D.Program where

open import Kics.Base
open import Kics.Runtime using (ID ; Decisions)
open import CA11C.Compressed using (at)
open import CA11C.Size using (nodes ; bits)
open import CA12D.Program using (lines)
open import CA14C.Program using (Keys ; Bits ; Guards ; Var ; Term ; var ; bit)
open import CA15A.Solve using (store ; by-store)
open import CA18D.Word using (length)
open import CA19B.Told using (told ; solved)
import CA26E.Pairs as Pairs
open import CA23F.Program using (Reader ; one ; several ; guard ; numbers ; truth ; _>>=_)
open import CA27D.Cost
open import CA27D.Index
open import Asking using (_&_)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Nat using (div-helper ; mod-helper)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

record Request : Set where
  constructor request
  field
    given  : Decisions
    width  : Nat
    keys   : Keys width
    guards : Guards width

-- The lowest bit first; 0 is the empty name. The first argument bounds the length.
name : Nat → Nat → ID
name zero    n       = []
name (suc f) zero    = []
name (suc f) (suc n) = truth (mod-helper 0 1 (suc n) 1) ∷ name f (div-helper 0 1 (suc n) 1)

word : (n : Nat) → Reader (Keys n)
word zero    ns = just (tt , ns)
word (suc m) ns = one ns >>= λ (i , ns) → word m ns >>= λ (is , ns) → just ((name i i , is) , ns)

decision : Reader (ID × Bool)
decision ns = one ns >>= λ (i , ns) → one ns >>= λ (b , ns) → just ((name i i , truth b) , ns)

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

place : (n : Nat) → Var n → Nat
place (suc n) (inl _) = 0
place (suc n) (inr x) = suc (place n x)

entry : (n : Nat) → Maybe (Term n) → String
entry n nothing            = " -"
entry n (just (bit true))  = " true"
entry n (just (bit false)) = " false"
entry n (just (var x))     = " " & primShowNat (place n x)

prefixes : Nat → Nat → (n : Nat) → Decisions → Keys n → String
prefixes zero    k n δ ks = "\n"
prefixes (suc c) k n δ ks = each (prefix k n δ ks) (each-key n ks) & " |" & prefixes c (suc k) n δ ks
  where
  each : Index n → List ID → String
  each T []       = ""
  each T (i ∷ is) = entry n (at T i) & each T is

shown : List Nat → String
shown []       = "\n"
shown (n ∷ ns) = primShowNat n & " " & shown ns

served : Char → Request → String
served 'i' (request δ n ks gs) = prefixes (suc n) 0 n δ ks
served 'n' (request δ n ks gs) = shown (length (Pairs.told n δ ks) ∷ length (indexed n δ ks) ∷ writes n δ ks ∷ asking n δ ks ∷ writing n δ ks ∷ making n δ ks ∷ nodes (index n δ ks) ∷ bits (index n δ ks) ∷ [])
served 'r' (request δ n ks gs) = rows-shown n (solved-by-index n δ ks gs)
served 'o' (request δ n ks gs) = rows-shown n (solved n δ ks gs)
served 'x' (request δ n ks gs) = rows-shown n (by-store n (indexed n [] ks ++ gs))
served 's' (request δ n ks gs) = possible (store n (indexed n δ ks ++ gs))
served 't' (request δ n ks gs) = possible (store n (Pairs.told n δ ks ++ gs))
served 'u' (request δ n ks gs) = possible (store n (told n δ ks ++ gs))
served 'a' (request δ n ks gs) = primShowNat (length (indexed n δ ks)) & "\n"
served 'b' (request δ n ks gs) = primShowNat (length (Pairs.told n δ ks)) & "\n"
served 'd' (request δ n ks gs) = primShowNat (length (told n δ ks)) & "\n"
served _   _                   = "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) = answer (numbers (suc (size cs)) cs >>= whole)
  where
  size : List Char → Nat
  size []       = 0
  size (_ ∷ cs) = suc (size cs)
  answer : Maybe Request → String
  answer (just r) = served e r
  answer nothing  = "not a request\n"

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []       = ""
  each (l ∷ ls) = line l & each ls
