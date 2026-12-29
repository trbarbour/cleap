{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33P, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. The requests are CA32Q's, with one question
-- and six ways more:
--
--   h   this step's `three-hidden`
--
--   u   this step's client, with so many rounds
--   U   its hunt alone, with this credit: p for a path, n for none, s for stopped, and what
--       is left
--   K   the keys alone: the price of one round
--   R   the keys and the first report, not settled: how many answers it has
--   y   the first answer alone, of this step's client
--   z   the same, of the ordinary search
--   x   the same, of the installed client
--   the others as in CA32Q.Program
--
-- For u, U and y the seventh number is the number of rounds.
module CA33P.Program where

open import Agda.Builtin.Nat using (_*_)
open import Kics.Base
open import Kics.Runtime using (ID; Decisions; Outcome; answers; search)
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
open import CA15E.Assignments using (Assignment)
open import CA19F.Package using (Route; hints-for; plain; route)
open import CA22O.Search using (Made; made)
open import CA22O.Use using (sum-keys; made-on)
open import CA28O.Preset using (route-after)
open import CA29Q.Program using (decide-by; bad)
open import CA30B.Controls using (args)
open import CA30C.Path using (bits; follow)
open import CA30Q.Desk using (Posed; posed; answer; certified)
open import CA30Q.Program using (settled-text)
import CA31C.Program as Requests
open Requests using (Wanted; wanted; keys-of)
import CA32Q.Program as Before
open import CA32C.Indexed using (Says; path; none; stopped)
open import CA32Q.Join using (start)
open import CA32Q.Metered using (hunt)
open import CA33P.Queries using (three-hidden-offer)
open import CA33P.Rule using (ask-ruled; rounds; one-round)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

size-of : {A : Set} → List A → Nat
size-of []       = 0
size-of (_ ∷ xs) = suc (size-of xs)

route-of : Wanted → Route
route-of (wanted Q k m n a δ ρ) = route-after δ (route (Posed.offer Q) [] (Posed.args Q))

first-text : Outcome (Nat × Nat) → String
first-text o = by (answers o)
  where
  by : List (Nat × Nat) → String
  by []            = "none\n"
  by ((x , y) ∷ _) = "(" & primShowNat x & "," & primShowNat y & ")\n"

ruled-by : Wanted → Outcome (Nat × Nat)
ruled-by (wanted Q k m n a δ ρ) = ask-ruled (rounds a) k m (follow (bits ρ)) (Posed.offer Q) [] (Posed.args Q) δ

respond : Char → Wanted → String
respond 'u' x = settled-text (ruled-by x)
respond 'y' x = first-text (ruled-by x)
respond 'z' (wanted Q k m n a δ ρ) = first-text (search m δ (Posed.its-tree Q))
respond 'x' (wanted Q k m n a δ ρ) = first-text (answer Q k m certified δ ρ)
respond 'K' x = on (route-of x)
  where
  on : Route → String
  on plain           = "h\n"
  on (hints-for t P) = primShowNat (one-round (sum-keys true P)) & "\n"
respond 'R' x@(wanted Q k m n a δ ρ) = on (route-of x)
  where
  on : Route → String
  on plain           = "h\n"
  on (hints-for t P) = with-keys (sum-keys true P)
    where
    with-keys : List ID → String
    with-keys ks = by (made-on k m true ks t P)
      where
      by : Made _ (Nat × Nat) → String
      by (made xs _ _) = primShowNat (size-of xs) & "\n"
respond 'U' x@(wanted Q k m n a δ ρ) = on (route-of x)
  where
  by : Says × Nat → String
  by (path _ _ , d) = "p " & primShowNat d & "\n"
  by (none _   , d) = "n " & primShowNat d & "\n"
  by (stopped  , d) = "s " & primShowNat d & "\n"
  on : Route → String
  on plain           = "h\n"
  on (hints-for t P) = with-keys (sum-keys true P)
    where
    with-credit : List ID → Nat → String
    with-credit ks c = by (hunt (follow (bits ρ)) c (start t P ks) c)
    with-keys : List ID → String
    with-keys ks = with-credit ks (a * one-round ks)
respond w   x = Before.respond w x

posed-by : Char → Nat → Nat → Nat → Maybe Posed
posed-by 'h' t b c = just (posed three-hidden-offer (args t b c) nothing)
posed-by q   t b c = Before.posed-by q t b c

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
    decided-as : Maybe Decisions → Maybe Decisions → String
    decided-as (just δ) (just ρ) = respond w (wanted Q k m n r δ ρ)
    decided-as _        _        = bad
    -- Without digits nobody needs the keys.
    by-digits : List Char → List Char → String
    by-digits [] [] = respond w (wanted Q k m n r [] [])
    by-digits ds ps = on (keys-of Q)
      where
      on : List ID → String
      on ks = decided-as (decide-by ds ks) (decide-by ps ks)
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
