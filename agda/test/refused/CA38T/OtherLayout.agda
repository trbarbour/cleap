{-# OPTIONS --safe --cubical-compatible #-}

-- The premise `Begins` can't be left out: a release that begins in another layout than the one that
-- is read. In the layout of the release it holds by `refl`, as in `accepted`.
-- expect: UnequalTerms
-- because: Order.z-first !=
module CA38T.OtherLayout where

open import Kics.Base
open import CA35I.Bundles using (bundle)
open import CA36I.Program using (bundle-rows)
open import CA37I.Adapter using (old; new; release-3)
open import CA37J.Owner using (nothing-yet)
open import CA37T.Owner using (later)
open import CA38T.Recorded using (Begins)

accepted : Begins bundle-rows (bundle 1 4 1) 0 old new nothing-yet (later release-3)
accepted = refl

not-so : Begins bundle-rows (bundle 1 4 1) 0 old old nothing-yet (later release-3)
not-so = refl
