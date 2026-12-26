{-# OPTIONS --safe --cubical-compatible #-}

-- The paths of one source derivation in two compiled forms of the program.
-- expect: UnequalTerms
-- because: false != true
module CA24D.OtherForm where

open import Kics.Base
open import CA10J.Linked using (source)
open import CA11J.Controls using (draws)
open import CA17A.Sorting using (map)
open import CA18A.Occurrences using (_‼_)
open import CA19I.Stores using (origins)
open import CA24D.Compiled using (repeated)
open import CA24D.Projection using (path-of)

accepted : source draws ≡ source (repeated draws)
accepted = refl

refused : map (path-of draws) (origins draws 0) ‼ 1 ≡ map (path-of (repeated draws)) (origins draws 0) ‼ 1
refused = refl
