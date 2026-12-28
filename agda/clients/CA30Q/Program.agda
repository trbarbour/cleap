{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30Q, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a question, a way, perhaps some
-- decisions, a slash, perhaps the decisions of a path, and five numbers: t, b and c of the
-- question, the solver's budget and the fuel. An empty line says nothing.
--
--   c change   d weighed   b bundle   x crossed   r kept-and-read   k kept-only   a area
--
--   c, a, i, o   the reply of the desk: certified, asking, indexed, ordinary
--   C, A, I      the same before a second search, where u is unknown
--   w            what could be known by one search: e if the desk has evidence, then the way of
--                CA29Q's path (h without hints, g good, r refused), then y or n for the named path
--
-- The decisions are a digit for each key, in their order: 0 is open, 1 for the first side and
-- 2 for the other one. If the first line is `=` and a policy, the other lines are one page.
-- Then their ways aren't looked at, and the number of answers and the status are printed.
module CA30Q.Program where

open import Kics.Base
open import Kics.Runtime using (Outcome; outcome; Status; ID; Decisions; Tree)
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
open import CA15E.Prune using (Told; not-known) renaming (it-is to told-is)
open import CA19F.Package using (Route; route)
open import CA28O.Preset using (route-after)
open import CA29Q.Program using (letter; listed; decide-by; keys-in; bad)
open import CA29Q.Proposal using (Way; without-hints; path-good; path-refused; way-of)
open import CA30C.Path using (path-route?)
open import CA30C.Use using (shown)
open import CA30Q.Desk
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

settled-text : Outcome (Nat × Nat) → String
settled-text (outcome xs s) = letter s & listed xs

first-text : List (Nat × Nat) × Told → String
first-text (xs , told-is s)   = letter s & listed xs
first-text (xs , not-known) = "u" & listed xs

known-by : Posed → Decisions → Decisions → String
known-by Q δ ρ = by-desk (Posed.evidence Q) & on (route-after δ (route (Posed.offer Q) [] (Posed.args Q)))
  where
  by-desk : {A : Set} → Maybe A → String
  by-desk (just _) = "e"
  by-desk nothing  = "-"
  by-path : Way → String
  by-path without-hints = "h"
  by-path path-good     = "g"
  by-path path-refused  = "r"
  named : Bool → String
  named true  = "y\n"
  named false = "n\n"
  on : Route → String
  on r = by-path (way-of r) & named (shown (path-route? ρ r))

policy : Char → Maybe Policy
policy 'c' = just certified
policy 'a' = just asking
policy 'i' = just indexed
policy 'o' = just ordinary
policy _   = nothing

respond : Char → Ask → String
respond 'C' (ask q k m δ ρ) = first-text (first-reply (pose q) k m certified δ ρ)
respond 'A' (ask q k m δ ρ) = first-text (first-reply (pose q) k m asking δ ρ)
respond 'I' (ask q k m δ ρ) = first-text (first-reply (pose q) k m indexed δ ρ)
respond 'w' (ask q k m δ ρ) = known-by (pose q) δ ρ
respond w   a               = by (policy w)
  where
  by : Maybe Policy → String
  by (just p) = settled-text (reply p a)
  by nothing  = bad

------------------------------------------------------------------------
-- Reading

question : Char → Nat → Nat → Nat → Maybe Question
question 'c' t b c = just (change t b c)
question 'd' t b c = just (weighed t b)
question 'b' t b c = just (bundle t b c)
question 'x' t b c = just (crossed t)
question 'r' t b c = just (kept-and-read t b)
question 'k' t b c = just (kept-only t b)
question 'a' t b c = just (area t b c)
question _   t b c = nothing

-- The numbers arrive with the last one first.
asked : Char → List Char → List Char → Maybe (List Nat) → Maybe Ask
asked q ds ps (just (m ∷ k ∷ c ∷ b ∷ t ∷ [])) = with-question (question q t b c)
  where
  keys-of : Posed → List ID
  keys-of Q = keys-in (route (Posed.offer Q) [] (Posed.args Q)) (Posed.its-tree Q)
  with-question : Maybe Question → Maybe Ask
  with-question nothing  = nothing
  with-question (just q) = by-digits ds ps
    where
    made : Maybe Decisions → Maybe Decisions → Maybe Ask
    made (just δ) (just ρ) = just (ask q k m δ ρ)
    made _        _        = nothing
    -- Without digits nobody needs the keys.
    by-digits : List Char → List Char → Maybe Ask
    by-digits [] [] = just (ask q k m [] [])
    by-digits ds ps = on (keys-of (pose q))
      where
      on : List ID → Maybe Ask
      on ks = made (decide-by ds ks) (decide-by ps ks)
asked _ _ _ _ = nothing

request : List Char → Maybe (Char × Ask)
request (q ∷ w ∷ cs) = decisions cs []
  where
  -- The digits come back in their order.
  back : List Char → List Char → List Char
  back []       ds = ds
  back (c ∷ cs) ds = back cs (c ∷ ds)
  with-way : Maybe Ask → Maybe (Char × Ask)
  with-way (just a) = just (w , a)
  with-way nothing  = nothing
  path : List Char → List Char → List Char → Maybe (Char × Ask)
  path []         ds ps = nothing
  path (' ' ∷ cs) ds ps = with-way (asked q ds (back ps []) (numbers 5 (' ' ∷ cs) []))
  path (c ∷ cs)   ds ps = path cs ds (c ∷ ps)
  decisions : List Char → List Char → Maybe (Char × Ask)
  decisions []         ds = nothing
  decisions ('/' ∷ cs) ds = path cs (back ds []) []
  decisions (c ∷ cs)   ds = decisions cs (c ∷ ds)
request _ = nothing

each : List (List Char) → String
each []        = ""
each ([] ∷ ls) = each ls
each (l ∷ ls)  = by (request l) & each ls
  where
  by : Maybe (Char × Ask) → String
  by (just (w , a)) = respond w a
  by nothing        = bad

one-page : Maybe Policy → List (List Char) → String
one-page nothing  ls = bad
one-page (just p) ls = by (all ls)
  where
  all : List (List Char) → Maybe (List Ask)
  all []        = just []
  all ([] ∷ ls) = all ls
  all (l ∷ ls)  = put (request l) (all ls)
    where
    put : Maybe (Char × Ask) → Maybe (List Ask) → Maybe (List Ask)
    put (just (_ , a)) (just as) = just (a ∷ as)
    put _              _         = nothing
  text : Nat × Status → String
  text (n , s) = primShowNat n & " " & letter s & "\n"
  by : Maybe (List Ask) → String
  by (just as) = text (total (page p as))
  by nothing   = bad

program : String → String
program input = start (lines (primStringToList input))
  where
  start : List (List Char) → String
  start (('=' ∷ p ∷ []) ∷ ls) = one-page (policy p) ls
  start ls                    = each ls
