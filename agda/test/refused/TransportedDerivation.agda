{-# OPTIONS --safe --cubical --guardedness #-}

-- On closed data, transport along univalence gives the other derivation up to a path.
-- The builtin equality in it doesn't reduce to `refl`. By hand and with the library
-- it does (Orders, Univalence.Compare).
-- expect: UnequalTerms
-- because: transpX-_≡_
module TransportedDerivation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)

import Kics.Base as K
import Kics.Bag as K
open import Kics.Runtime using (Decisions; ID; Tree; Derivation)
open import Link.Follow using (Corresponds)
open import Orders
open import Univalence.Bridge
import Univalence.ByTransport as Transport
open import Univalence.Compare

moved-derivation : fst (Transport.located K.[] left-first right-first two-orders i (one-order , i-left)) ≡ other-order
moved-derivation = refl
