{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11H, the compiled program as a function from a request to what is printed. A
-- request is `<engine><query><demand> <t> <b> <c> <fuel>`:
--
--   engine  ls lw ts tw: CA10J's four searches      dd: the nested loops of CA11H.Direct, which take no notice of the fuel
--   query   t `change`      l `redrawn` (not for dd)
--   demand  r the status and every pair      v the status, the number of pairs and the sum of their numbers
--           1 the first pair, or `none`      s the status alone (r v 1 s are what a client can ask of an outcome)
--           c what the search meets          b the same up to the first answer (CA11H.Counts; not for dd)
--
-- No proof is imported.
module CA11H.Program where

open import Kics.Base
open import Kics.Runtime
open import Meaning.Demand using (nat; _⊗_)
open import Asking using (number; last; showValue; showOutcome; _&_)
open import CA10F.Program using (totals; showStatus)
open import CA10J.Searches using (Store; Join; searchBy; list; trie; strict; waiting)
open import CA11H.Workload using (Query; tied; loose; tree)
open import CA11H.Direct using (direct)
open import CA11H.Counts
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

data Engine : Set where
  searching : Store → Join → Engine
  loops     : Engine

data Demand : Set where
  render values first ended : Demand

data Asked : Set where
  outcome-of : Demand → Asked
  met-in     : Extent → Asked

engine : Char → Char → Maybe Engine
engine 'l' 's' = just (searching list strict)
engine 'l' 'w' = just (searching list waiting)
engine 't' 's' = just (searching trie strict)
engine 't' 'w' = just (searching trie waiting)
engine 'd' 'd' = just loops
engine _   _   = nothing

query : Char → Maybe Query
query 't' = just tied
query 'l' = just loose
query _   = nothing

asked : Char → Maybe Asked
asked 'r' = just (outcome-of render)
asked 'v' = just (outcome-of values)
asked '1' = just (outcome-of first)
asked 's' = just (outcome-of ended)
asked 'c' = just (met-in whole)
asked 'b' = just (met-in until-first)
asked _   = nothing

show : Demand → Outcome (Nat × Nat) → String
show render o = showOutcome (nat ⊗ nat) o
show values o with totals (nat ⊗ nat) (answers o) 0 0
... | count , sum = showStatus (status o) & " " & primShowNat count & " " & primShowNat sum & "\n"
show first o with answers o
... | []    = "none\n"
... | v ∷ _ = showValue (nat ⊗ nat) v & "\n"
show ended o = showStatus (status o) & "\n"

showMet : Met → String
showMet (met a b c d e) = primShowNat a & " " & primShowNat b & " " & primShowNat c & " " & primShowNat d & " " & primShowNat e & "\n"

refused : String
refused = "not a request\n"

perform : Engine → Query → Asked → (t b c fuel : Nat) → String
perform (searching s j) q (outcome-of d) t b c fuel = show d (searchBy s j fuel (tree q t b c))
perform (searching s j) q (met-in x)     t b c fuel = showMet (count x fuel [] (tree q t b c))
perform loops tied (outcome-of d) t b c fuel = show d (outcome (direct t b c) exhausted)
perform loops _    _              t b c fuel = refused

numbers : Nat → List Char → Maybe (List Nat)
numbers zero    cs = nothing
numbers (suc zero) cs with last cs
... | just n  = just (n ∷ [])
... | nothing = nothing
numbers (suc k) cs with number cs
... | just (n , ' ' ∷ ds) with numbers k ds
...   | just ns = just (n ∷ ns)
...   | nothing = nothing
numbers (suc k) cs | _ = nothing

program : String → String
program input = read (primStringToList input)
  where
  with-numbers : Maybe Engine → Maybe Query → Maybe Asked → Maybe (List Nat) → String
  with-numbers (just e) (just q) (just a) (just (t ∷ b ∷ c ∷ fuel ∷ [])) = perform e q a t b c fuel
  with-numbers _ _ _ _ = refused

  read : List Char → String
  read (s ∷ j ∷ q ∷ d ∷ ' ' ∷ cs) = with-numbers (engine s j) (query q) (asked d) (numbers 4 cs)
  read _                          = refused
