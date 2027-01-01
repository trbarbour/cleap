{-# OPTIONS --safe --cubical-compatible #-}

-- The screen has the sum first, and the user says z first. That is no evidence for this search.
-- `known` is.
-- expect: UnequalTerms
-- because: CA36I.Layouts.Order.sum-first != CA36I.Layouts.Order.z-first of
module CA38I.AnotherLayout where

open import Kics.Base
open import CA35I.Bundles using (bundle)
open import CA36I.Program using (bundle-rows)
open import CA37I.Adapter using (old; new)
open import CA38I.Between using (Belongs; as-it-is)
open import CA38I.Resume using (layout-is)

known : Belongs bundle-rows (bundle 1 4 1) 0 old old 90 (layout-is old)
known = as-it-is

mistaken : Belongs bundle-rows (bundle 1 4 1) 0 old old 90 (layout-is new)
mistaken = as-it-is
