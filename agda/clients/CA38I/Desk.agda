{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38I, CA37T.Desk with one more way to begin again, for a user who has no text left:
--
--   k b t c first code number     such as    k 1 4 1 0 85 20
--
-- The code is that of the layout on the screen (CA36I.Envelope.layout-code), and the number is the
-- last one on the screen, or 0. The lines after it are those of CA37T.Desk. Input that begins with l
-- or o is for CA37T.Desk.either.
module CA38I.Desk where

open import Kics.Base
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Nat using (_==_)
open import Agda.Builtin.String using (String; primStringToList)
open import CA22M.Program using (words)
open import CA35I.Bundles using (Bundle; bundle)
open import CA36I.Envelope using (layout-code; layouts)
open import CA36I.Layouts using (Layout)
open import CA36I.Program using (bundle-rows)
open import CA37I.Adapter using (old)
open import CA37J.Owner using (Held)
open import CA37T.Desk as Before using (serve)
open import CA38I.Resume using (resume; layout-is)
open import Saved.Driver using (Words; naturals; none)

layout-with : Nat → List Layout → Maybe Layout
layout-with n []       = nothing
layout-with n (l ∷ ls) = by (layout-code l == n)
  where
  by : Bool → Maybe Layout
  by true  = just l
  by false = layout-with n ls

reverse-on : List Char → List Char → List Char
reverse-on []       ds = ds
reverse-on (c ∷ cs) ds = reverse-on cs (c ∷ ds)

again-at : List Char → List Char → String
again-at so-far []          = none
again-at so-far ('\n' ∷ cs) = by (naturals 6 (words (reverse-on so-far [])))
  where
  goes-on : Bundle → Nat → Maybe Held → String
  goes-on q first (just h) = serve q first h [] cs
  goes-on q first nothing  = none
  in-layout : Bundle → Nat → Nat → Maybe Layout → String
  in-layout q first n (just l) = goes-on q first (resume bundle-rows q first old 0 (layout-is l) n)
  in-layout q first n nothing  = "no such layout\n"
  by : Maybe (List Nat × Words) → String
  by (just (b ∷ t ∷ c ∷ first ∷ l ∷ n ∷ [] , [])) = in-layout (bundle b t c) first n (layout-with l layouts)
  by _                                            = none
again-at so-far (c ∷ cs)    = again-at (c ∷ so-far) cs

either : String → String
either input = by (primStringToList input)
  where
  by : List Char → String
  by ('k' ∷ ' ' ∷ rest) = again-at [] rest
  by _                  = Before.either input
