{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38T, one command after a stop, from the transcript itself. The input is
--
--   t b t c first code      such as    t 1 4 1 0 183
--   a command as in CA37T.Desk          3 l 90 - - p1,99
--   the transcript
--
-- The code is that of the layout of the transcript, or 0 to take it from a text in there. The output
-- is that of the command, or why the transcript can't be used. With n in place of t there is no
-- command, and the output is the number, and how many characters at the end aren't a line. These have
-- to be taken off the transcript before anything is added to it (CA38T.Controls.glued).
--
-- Any other input is for CA38I.Desk.either.
module CA38T.Desk where

open import Kics.Base
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Nat using (_==_)
open import Agda.Builtin.String using (String; primStringToList; primStringFromList; primShowNat)
open import Asking using (_&_)
open import CA11F.Machine using (length)
open import CA22M.Program using (words)
open import CA35I.Bundles using (Bundle; bundle)
open import CA36I.Envelope using (layouts)
open import CA36I.Layouts using (Layout)
open import CA36I.Program using (bundle-rows)
open import CA37I.Adapter using (old)
open import CA37J.Owner using (Held)
open import CA37T.Desk using (serve)
open import CA38I.Desk as Before using (layout-with)
open import CA38I.Resume using (resume; layout-is)
open import CA38J.Lines using (Lines; in-lines; read-lines)
open import CA38T.Recover
open import Saved.Driver using (Words; naturals; none; letters)

why-not : Trouble → String
why-not (not-a-line w)   = "no such line: " & primStringFromList w & "\n"
why-not (too-small n m)  = "the number " & primShowNat m & " can't follow " & primShowNat n & "\n"
why-not (other-text n t) = "not the text of this search, layout and number " & primShowNat n & ": " & primStringFromList (letters t) & "\n"

module _ (q : Bundle) (first : Nat) where

  command-after : List Char → Layout → Recovered → String
  command-after c l (stops-at why)   = why-not why
  command-after c l (goes-on _ _ n) = by (resume bundle-rows q first old 0 (layout-is l) n)
    where
    by : Maybe Held → String
    by (just h) = serve q first h [] (c ++ '\n' ∷ [])
    by nothing  = none

  number-only : Recovered → String
  number-only (stops-at why)      = why-not why
  number-only (goes-on _ rest n) = "after " & primShowNat n & ", without the last " & primShowNat (length rest) & " characters\n"

  from-lines : Layout → List (List Char) → List Char → Recovered
  from-lines l ws rest = checked bundle-rows q first old l (read-lines l ws rest)

  in-code : Nat → List (List Char) → (Layout → String) → String
  in-code c ws f = by (c == 0)
    where
    if-any : Maybe Layout → String → String
    if-any (just l) _ = f l
    if-any nothing  s = s
    by : Bool → String
    by true  = if-any (first-text old ws) "no text in it names the layout\n"
    by false = if-any (layout-with c layouts) "no such layout\n"

either : String → String
either input = by (in-lines (primStringToList input))
  where
  headed : Maybe (List Nat × Words) → (Bundle → Nat → Nat → String) → String
  headed (just (b ∷ t ∷ c ∷ first ∷ l ∷ [] , [])) f = f (bundle b t c) first l
  headed _                                        f = none
  by : Lines → String
  by (('t' ∷ ' ' ∷ h) ∷ c ∷ ws , rest) = headed (naturals 5 (words h)) λ q first l → in-code q first l ws λ l → command-after q first c l (from-lines q first l ws rest)
  by (('n' ∷ ' ' ∷ h) ∷ ws , rest)     = headed (naturals 5 (words h)) λ q first l → in-code q first l ws λ l → number-only q first (from-lines q first l ws rest)
  by _                                  = Before.either input
