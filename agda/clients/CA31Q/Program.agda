{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31Q, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. The requests are CA31C's, with two ways more:
--
--   j   this step's client: one report, a hunt, and settling from the report
--   t   CA31B's client, which tries the named path and settles from the report
--   s   CA31C's client, which hunts and then searches again from the start
--   the others as in CA31C.Program
module CA31Q.Program where

open import Kics.Base
open import Kics.Runtime using (ID; Decisions)
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
open import CA29Q.Program using (decide-by; bad)
open import CA30C.Path using (bits; follow)
open import CA30Q.Desk using (Posed)
open import CA30Q.Program using (settled-text)
open import CA31B.Settle using (settle-path)
import CA31C.Program as Before
open Before using (Wanted; wanted; posed-by; keys-of)
open import CA31Q.Join using (ask-joined)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList)

respond : Char → Wanted → String
respond 'j' (wanted Q k m n r δ ρ) = settled-text (ask-joined k m n r (follow (bits ρ)) (Posed.offer Q) [] (Posed.args Q) δ)
respond 't' (wanted Q k m n r δ ρ) = settled-text (settle-path k m (Posed.offer Q) [] (Posed.args Q) δ ρ)
respond w   x                      = Before.respond w x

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
  path : List Char → List Char → List Char → String
  path []         ds ps = bad
  path (' ' ∷ cs) ds ps = answered q w ds (back ps []) (numbers 7 (' ' ∷ cs) [])
  path (c ∷ cs)   ds ps = path cs ds (c ∷ ps)
  decisions : List Char → List Char → String
  decisions []         ds = bad
  decisions ('/' ∷ cs) ds = path cs (back ds []) []
  decisions (c ∷ cs)   ds = decisions cs (c ∷ ds)
request _ = bad

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []        = ""
  each ([] ∷ ls) = each ls
  each (l ∷ ls)  = request l & each ls
