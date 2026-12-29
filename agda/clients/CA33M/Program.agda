{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33M, the plan and its desk as a compiled client, with the coin queries. A line of its input is
--
--   g <number> <wanted> <longest> <budget> / <opening>    the plan for so many transitions, and what the
--                                                         desk says of its pages, for people
--   u <number> <longest> <budget> / <opening>             the same without a known end, by `as-far`
--   h <number> <wanted> <longest> <budget> /              only how many pages are planned
--
-- and otherwise one of CA32M.Program, with pages that are given. Budgets and openings are written as there.
-- A desk declines a page that begins at a number which isn't free. No proof is imported.
module CA33M.Program where

open import Kics.Base
open import Asking using (number; _&_)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (Request)
open import CA22M.Program using (only; words)
open import CA25I.Desk using (Command; open-text)
open import CA25I.Program using (commands)
open import CA29K.Program using (for-people)
open import CA30M.Returning using (refuse-it)
open import CA32M.Moving
import CA32M.Program as Given
open import CA33M.Planning
open import Saved.Coins
open import Saved.Header using (as-stored)
open import Saved.Program using (none)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

quotas-of : List Request → String
quotas-of []       = "\n"
quotas-of (r ∷ rs) = " " & primShowNat (Request.quota r) & quotas-of rs

shown : (List Request → String) → Planned → String
shown f nothing-left              = "nothing left\n"
shown f no-length                 = "no length\n"
shown f (short-of (needs C m P)) = "needs " & primShowNat C & " " & primShowNat m & " " & primShowNat P & "\n"
shown f (these rs)                = f rs

with-desk : Budget → List (Command coins) → List Request → String
with-desk b (open-text l as-stored q h s ∷ []) rs = "pages" & quotas-of rs & for-people (Given.At.at-desk refuse-it b (going-on coins l q h s rs))
with-desk b _ rs = none

how-many : List Request → String
how-many rs = primShowNat (length rs) & "\n"

given : List (List Char) → (List Budget → List (Command coins) → String) → String
given ws f with Given.budgets ws
... | nothing         = none
... | just (bs , ws′) with commands ws′
...   | just cs = f bs cs
...   | nothing = none

known : Maybe Nat → Maybe Nat → Maybe Nat → List (List Char) → String
known (just T) (just D) (just L) ws = given ws by
  where
  by : List Budget → List (Command coins) → String
  by (b ∷ []) cs = shown (with-desk b cs) (planned T D L b)
  by _        cs = none
known _ _ _ ws = none

counted : Maybe Nat → Maybe Nat → Maybe Nat → List (List Char) → String
counted (just T) (just D) (just L) ws = given ws by
  where
  by : List Budget → List (Command coins) → String
  by (b ∷ []) [] = shown how-many (planned T D L b)
  by _        _  = none
counted _ _ _ ws = none

not-known : Maybe Nat → Maybe Nat → List (List Char) → String
not-known (just T) (just L) ws = given ws by
  where
  by : List Budget → List (Command coins) → String
  by (b ∷ []) cs = with-desk b cs (as-far T L b)
  by _        cs = none
not-known _ _ ws = none

perform : List (List Char) → String
perform (('g' ∷ []) ∷ T ∷ D ∷ L ∷ ws) = known (only (number T)) (only (number D)) (only (number L)) ws
perform (('h' ∷ []) ∷ T ∷ D ∷ L ∷ ws) = counted (only (number T)) (only (number D)) (only (number L)) ws
perform (('u' ∷ []) ∷ T ∷ L ∷ ws)     = not-known (only (number T)) (only (number L)) ws
perform ws                            = Given.perform ws

program : String → String
program input = perform (words (primStringToList input))
