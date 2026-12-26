{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22O: the solver has the keys of the sum, and gets the index of the keys of all
-- draws. The unknowns of an index are those of its own list, so the types differ.
-- expect: UnequalTerms
-- because: CA19F.Program.keysᴱ (Point.scope P) (Point.numbers P) !=
module CA22O.OtherIndex where

open import Kics.Base
open import CA18B.Hints using (size)
open import CA19F.Program using (Point)
open import CA19G.Tools using (Tools)
open import CA20F.Support using (support)
open import CA22O.Use

accepted : (P : Point) → Tools (Point.scope P) (support P)
accepted P = tools-for 99 6 true P (sum-keys false P)

wrong : (P : Point) → Tools (Point.scope P) (support P)
wrong P = tools-for 99 6 true P (draw-keys false P)
