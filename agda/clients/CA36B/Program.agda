{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36B, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The
-- verified core doesn't import it. A request is a way and seven numbers: b, t, c, u, v, the solver's
-- budget and the fuel.
--   o  the ordinary guarded search        n  how many nodes it touches
--   p  CA35Q's caller for the guard, which has no package and falls back to the ordinary search
--   t  the solver for the target          d  with the exclusion when it's decided     s  when it's known
--   T, D, S  the same, with four counts: nodes, exclusions asked, forced, branches refuted
module CA36B.Program where

open import Kics.Base
open import Kics.Runtime using (Outcome; search)
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
open import CA15E.Sound using (nodes)
open import CA28O.Program using (whole-text; bad)
open import CA28O.Way using (all-on)
open import CA31B.Settle using (settle-tried)
open import CA35B.Guarded using (except-at)
open import CA35Q.Caller using (except-offer) renaming (numbers to arguments)
open import CA36B.Guard
open import CA36B.Walk
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

counted : Counts → String
counted (counts t a x r) = primShowNat t & " " & primShowNat a & " " & primShowNat x & " " & primShowNat r & "\n"

respond : Char → Maybe (List Nat) → String
respond w (just (m ∷ k ∷ v ∷ u ∷ c ∷ t ∷ b ∷ [])) = by w
  where
  by : Char → String
  by 'o' = whole-text (search m [] (except-at [] b t c u v))
  by 'n' = primShowNat (nodes m [] (except-at [] b t c u v)) & "\n"
  by 'p' = whole-text (settle-tried k m except-offer [] (arguments b t c u v) [] all-on)
  by 't' = whole-text (ask-guard target-only k m [] b t c u v [])
  by 'd' = whole-text (ask-guard when-decided k m [] b t c u v [])
  by 's' = whole-text (ask-guard when-known k m [] b t c u v [])
  by 'T' = counted (counts-of (guard-made target-only k m [] b t c u v []))
  by 'D' = counted (counts-of (guard-made when-decided k m [] b t c u v []))
  by 'S' = counted (counts-of (guard-made when-known k m [] b t c u v []))
  by _   = bad
respond _ _ = bad

line : List Char → String
line []       = ""
line (w ∷ cs) = respond w (numbers 7 cs [])

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []       = ""
  each (l ∷ ls) = line l & each ls
