{-# OPTIONS --safe --cubical-compatible #-}

-- The host checks positivity of a data type defined by reflection.
-- refused: NotStrictlyPositive
module NotPositive where

open import Kics.Base
open import Kics.Lift
open import Agda.Builtin.Reflection using (declareData; defineData; agda-sort; lit; def)

unquoteDecl data Bad constructor bad =
  declareData Bad zero (agda-sort (lit zero)) >>
  defineData Bad ((bad , quantity (arrows (arrows (def Bad [] ∷ []) (def Bad []) ∷ []) (def Bad []))) ∷ [])
