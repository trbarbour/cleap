{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11J, a compiled client that chooses its engine at run time. A request is
-- `<store><join><member><demand> <n> <fuel>`, as in CA10J.Program:
--
--   store   l the list   t the trie   c the trie with compressed paths
--   join    s strict   w waiting       (`==` in place of both: `reference`)
--   member  those of CA10J.Program: u `upTo n`, t `triangle n`, d three choices after n calls, ...
--   demand  r the status and every answer   1 the first answer alone   s the status alone
--
-- No proof is imported.
module CA11J.Program where

open import Kics.Base
open import Kics.Runtime
open import Meaning.Demand using (Ty; Val)
open import Asking using (number; last; showValue; showOutcome; _&_)
open import CA10F.Program using (showStatus)
open import CA10J.Program using (Work; work; works)
open import CA11J.Engines
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList)

engine : Char → Char → Maybe Engine
engine '=' '=' = just reference
engine 'l' 's' = just (list with-join strict)
engine 'l' 'w' = just (list with-join waiting)
engine 't' 's' = just (trie with-join strict)
engine 't' 'w' = just (trie with-join waiting)
engine 'c' 's' = just (compressed with-join strict)
engine 'c' 'w' = just (compressed with-join waiting)
engine _   _   = nothing

show : (τ : Ty) → Char → Outcome (Val τ) → String
show τ 'r' o = showOutcome τ o
show τ 's' o = showStatus (status o) & "\n"
show τ '1' o with answers o
... | []    = "none\n"
... | v ∷ _ = showValue τ v & "\n"
show τ _   o = "not a request\n"

perform : Engine → Work → Char → Nat → String
perform e (work τ t) d fuel = show τ d (search-by e fuel t)

program : String → String
program input = read (primStringToList input)
  where
  with-numbers : Maybe Engine → Char → Char → Maybe (Nat × List Char) → String
  with-numbers (just e) w d (just (n , ' ' ∷ cs)) with works w n | last cs
  ... | just x | just fuel = perform e x d fuel
  ... | _      | _         = "not a request\n"
  with-numbers _ _ _ _ = "not a request\n"

  read : List Char → String
  read (s ∷ j ∷ w ∷ d ∷ ' ' ∷ cs) = with-numbers (engine s j) w d (number cs)
  read _                          = "not a request\n"
