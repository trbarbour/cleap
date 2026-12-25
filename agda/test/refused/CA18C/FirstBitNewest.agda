{-# OPTIONS --safe --cubical-compatible #-}

-- With the first bit as the newest unknown the rows come in another order.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA18C.FirstBitNewest where

open import Kics.Base
open import CA13H.Store using (start)
open import CA13H.Enumerate using (listed)
open import CA15B.Program using (none)
open import CA15B.Count using (fill)
open import CA15D.Rows using (map)
open import CA18C.Spec
open import CA18C.Regions
open import CA18C.Exact using (bits)
open import CA18C.Whole
open import CA18C.Controls

accepted : map (bits 2) (listed 2 (region 2 (none 2))) ≡ fill 2 (none 2)
accepted = refl

refused : map swapped (listed 2 (start 2)) ≡ fill 2 (none 2)
refused = refl
