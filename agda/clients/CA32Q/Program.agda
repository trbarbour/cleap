{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32Q, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. The requests are CA31Q's, with one question
-- and two ways more:
--
--   n   this step's `two-hidden`
--
--   q   this step's client
--   m   its hunt alone: p for a path, n for none, with the probes that it needed, or s for
--       stopped, and in each case the credit that is left
--   the others as in CA31Q.Program
--
-- For q and m the seventh number is the credit.
module CA32Q.Program where

open import Kics.Base
open import Kics.Runtime using (ID; Decisions)
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
open import CA19F.Package using (Route; hints-for; plain; route)
open import CA22O.Use using (sum-keys)
open import CA28O.Preset using (route-after)
open import CA29Q.Program using (decide-by; bad)
open import CA30B.Controls using (args)
open import CA30C.Path using (bits; follow)
open import CA30Q.Desk using (Posed; posed)
open import CA30Q.Program using (settled-text)
import CA31C.Program as Requests
open Requests using (Wanted; wanted; keys-of)
import CA31Q.Program as Before
open import CA32C.Indexed using (Says; path; none; stopped)
open import CA32Q.Join using (start; ask-capped)
open import CA32Q.Metered using (hunt)
open import CA32Q.Queries using (two-hidden-offer)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Nat using (_-_)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

respond : Char → Wanted → String
respond 'q' (wanted Q k m n c δ ρ) = settled-text (ask-capped k m n c (follow (bits ρ)) (Posed.offer Q) [] (Posed.args Q) δ)
respond 'm' (wanted Q k m n c δ ρ) = on (route-after δ (route (Posed.offer Q) [] (Posed.args Q)))
  where
  by : Says × Nat → String
  by (path _ l , d) = "p " & primShowNat (n - l) & " " & primShowNat d & "\n"
  by (none l   , d) = "n " & primShowNat (n - l) & " " & primShowNat d & "\n"
  by (stopped  , d) = "s " & primShowNat d & "\n"
  on : Route → String
  on plain           = "h\n"
  on (hints-for t P) = by (hunt (follow (bits ρ)) n (start t P (sum-keys true P)) c)
respond w   x                      = Before.respond w x

posed-by : Char → Nat → Nat → Nat → Maybe Posed
posed-by 'n' t b c = just (posed two-hidden-offer (args t b c) nothing)
posed-by q   t b c = Requests.posed-by q t b c

------------------------------------------------------------------------
-- Reading, as in CA31C.Program

-- What is printed for a question and a way with these digits. The numbers arrive with the
-- last one first.
answered : Char → Char → List Char → List Char → Maybe (List Nat) → String
answered q w ds ps (just (r ∷ n ∷ m ∷ k ∷ c ∷ b ∷ t ∷ [])) = with-question (posed-by q t b c)
  where
  with-question : Maybe Posed → String
  with-question nothing  = bad
  with-question (just Q) = by-digits ds ps
    where
    made : Maybe Decisions → Maybe Decisions → String
    made (just δ) (just ρ) = respond w (wanted Q k m n r δ ρ)
    made _        _        = bad
    -- Without digits nobody needs the keys.
    by-digits : List Char → List Char → String
    by-digits [] [] = respond w (wanted Q k m n r [] [])
    by-digits ds ps = on (keys-of Q)
      where
      on : List ID → String
      on ks = made (decide-by ds ks) (decide-by ps ks)
answered _ _ _ _ _ = bad

request : List Char → String
request (q ∷ w ∷ cs) = decisions cs []
  where
  -- The digits come back in their order.
  back : List Char → List Char → List Char
  back []       ds = ds
  back (c ∷ cs) ds = back cs (c ∷ ds)
  with-path : List Char → List Char → List Char → String
  with-path []         ds ps = bad
  with-path (' ' ∷ cs) ds ps = answered q w ds (back ps []) (numbers 7 (' ' ∷ cs) [])
  with-path (c ∷ cs)   ds ps = with-path cs ds (c ∷ ps)
  decisions : List Char → List Char → String
  decisions []         ds = bad
  decisions ('/' ∷ cs) ds = with-path cs (back ds []) []
  decisions (c ∷ cs)   ds = decisions cs (c ∷ ds)
request _ = bad

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []        = ""
  each ([] ∷ ls) = each ls
  each (l ∷ ls)  = request l & each ls
