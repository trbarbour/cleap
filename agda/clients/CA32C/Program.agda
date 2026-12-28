{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32C, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. The requests are CA31C's. There are four new
-- ways, each a hunt alone, with a word, the probes that it needed, and the path:
--
--   x   this step's hunt, with an index
--   y   the same, and the decisions are in the index from the start
--   z   CA31C's hunt with a list, and the decisions are in the list from the start
--   Z   CA31C's hunt as x, after the decisions
--   the others as in CA31C.Program
--
-- For x and Z the query is taken after the decisions, so that no hunt meets their keys.
module CA32C.Program where

open import Kics.Base
open import Kics.Runtime using (ID; Decisions)
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
open import CA15E.Assignments using (Assignment)
open import CA19F.Package using (Route; hints-for; plain; route)
open import CA22O.Right using (same-sum-keys)
open import CA22O.Use using (sum-keys)
open import CA28O.Preset using (route-after)
open import CA29Q.Program using (decide-by; bad)
open import CA30C.Path using (bits; follow)
open import CA30Q.Desk using (Posed)
import CA31C.Program as Before
open Before using (Wanted; wanted; posed-by; keys-of)
open import CA31C.Hunt using (Reply; a-path; none; stopped)
import CA31C.Look as List-look
open import CA32C.Look using (look)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Nat using (_-_)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

-- With an index or with a list, and with decisions from the start
hunt-text : (index : Bool) → Decisions → Route → Wanted → String
hunt-text index δ r (wanted Q k m n _ _ ρ) = on r
  where
  digits : Assignment → List ID → String
  digits e []       = ""
  digits e (i ∷ is) = digit (e i) & digits e is
    where
    digit : Bool → String
    digit false = "1"
    digit true  = "2"
  by : {P : Assignment → Set} → Reply (Σ Assignment P) → String
  by (a-path (e , _) l) = "p " & primShowNat (n - l) & " " & digits e (keys-of Q) & "\n"
  by (none _ l)         = "n " & primShowNat (n - l) & "\n"
  by stopped            = "s\n"
  on : Route → String
  on plain           = "h\n"
  on (hints-for t P) = with-one index
    where
    with-one : Bool → String
    with-one true  = by (look (follow (bits ρ)) t P (sum-keys true P) (same-sum-keys true P) δ n)
    with-one false = by (List-look.look 0 (follow (bits ρ)) t P (sum-keys true P) (same-sum-keys true P) δ n)

route-of : Posed → Route
route-of Q = route (Posed.offer Q) [] (Posed.args Q)

respond : Char → Wanted → String
respond 'x' x = hunt-text true  [] (route-after (Wanted.decided x) (route-of (Wanted.asked x))) x
respond 'Z' x = hunt-text false [] (route-after (Wanted.decided x) (route-of (Wanted.asked x))) x
respond 'y' x = hunt-text true  (Wanted.decided x) (route-of (Wanted.asked x)) x
respond 'z' x = hunt-text false (Wanted.decided x) (route-of (Wanted.asked x)) x
respond w   x = Before.respond w x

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
