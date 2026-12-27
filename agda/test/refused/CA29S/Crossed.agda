{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29S: a path is claimed for a query whose repeated key would have to be both false
-- and true, for one draw and for the other.
-- expect: UnequalTerms
-- because: false != true
module CA29S.Crossed where

open import Kics.Base
open import Search.Programs using (numᴸ)
open import CA19F.Package using (route)
open import CA19F.Queries using (weighed-offer)
open import CA28O.Way using (all-on)
open import CA29S.Controls using (accepted)
open import CA29S.Queries using (crossed-offer)
open import CA29S.Weighed using (weighed-args)

neighbour : accepted [] all-on (route weighed-offer [] (weighed-args 2 9)) ≡ true
neighbour = refl

refused : accepted [] all-on (route crossed-offer [] (tt , numᴸ 9)) ≡ true
refused = refl
