{-# OPTIONS --safe --cubical-compatible #-}

-- With one unit more the page of the paths has another row at its second place. The page of the request has the same rows.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA25H.PathPage where

open import Kics.Base
open import CA19B.Plan using (tree)
open import CA20C.Controls using (xyz ; three)
open import CA23H.Page using (page)
open import CA24L.Slice using (slice)
open import CA25H.Controls using (rows-of)

accepted : rows-of (slice 3 xyz 2 [] (tree three) 4 2) ≡ rows-of (slice 3 xyz 1 [] (tree three) 4 2)
accepted = refl

refused : rows-of (page 3 xyz 2 [] (tree three) 4 2) ≡ rows-of (page 3 xyz 1 [] (tree three) 4 2)
refused = refl
