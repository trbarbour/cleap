{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26D, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   d    the tuples, the solutions and the assignments, from one walk over the store
--   l    the exhaustive way: the tuples and the solutions, from the list of the solutions
--   p    the tuples by CA21J's readout, which asks for each prefix of bits whether any is left
--   x    wrong on purpose: one factor 2 for each chosen position
-- The numbers are read as in CA23F's program: how many keys are requested, the keys, how many are
-- decided, each with its key and 0 or 1, how many positions, their keys, how many guards, the
-- guards, how many positions are chosen, and the chosen ones.
module CA26D.Program where

open import Kics.Base
open import Kics.Runtime using (Decisions)
open import CA12D.Program using (lines)
open import CA14C.Program using (Keys ; Guards)
open import CA15A.Translate using (problem)
open import CA15B.Count using (twice^)
open import CA15C.Finite using (size ; val-discrete)
open import CA19B.Told using (told)
open import CA23F.Program using (Reader ; one ; word ; several ; decision ; position ; guard ; numbers ; _>>=_)
open import CA24K.Exact using (free-tuples)
open import CA26D.Count
open import CA26D.Listed using (all-shown ; once-each)
open import Asking using (_&_)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

record Request : Set where
  constructor request
  field
    asked  : Nat
    wanted : Keys asked
    given  : Decisions
    width  : Nat
    keys   : Keys width
    guards : Guards width
    many   : Nat
    chosen : Chosen width many

choice : (n j : Nat) → Reader (Chosen n j)
choice n zero    ns = just (tt , ns)
choice n (suc j) ns = choice n j ns >>= λ (s , ns) → one ns >>= λ (k , ns) → position n k >>= λ x → just ((s , x) , ns)

whole : List Nat → Maybe Request
whole ns = one ns >>= λ (m , ns) → word m ns >>= λ (ws , ns) → one ns >>= λ (k , ns) → several decision k ns >>= λ (δ , ns) →
  one ns >>= λ (n , ns) → word n ns >>= λ (ks , ns) → one ns >>= λ (g , ns) → several (guard n) g ns >>= λ (gs , ns) →
  one ns >>= λ (j , ns) → choice n j ns >>= λ (s , ns) → done ns (request m ws δ n ks gs j s)
  where
  done : List Nat → Request → Maybe Request
  done []      r = just r
  done (_ ∷ _) r = nothing

served : Char → Request → String
served 'd' (request m ws δ n ks gs j s) = by (counted m ws n j s δ ks gs)
  where
  by : Maybe Factors → String
  by k = primShowNat (tuples k) & " " & primShowNat (solutions k) & " " & primShowNat (assignments k) & "\n"
served 'l' (request m ws δ n ks gs j s) = by (all-shown n j s δ ks gs)
  where
  by : List _ → String
  by vs = primShowNat (size (once-each (val-discrete j) vs)) & " " & primShowNat (size vs) & "\n"
served 'p' (request m ws δ n ks gs j s) = by (problem n (told n δ ks ++ gs))
  where
  by : Maybe _ → String
  by nothing   = "0\n"
  by (just ds) = primShowNat (size (free-tuples n j (aged-choice n j s) ds)) & "\n"
served 'x' (request m ws δ n ks gs j s) = primShowNat (twice^ j) & "\n"
served _   _                            = "not a request\n"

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
