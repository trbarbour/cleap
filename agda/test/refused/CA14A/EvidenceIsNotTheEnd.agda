{-# OPTIONS --safe --cubical-compatible #-}

-- Evidence that only failures wait doesn't make the search exhausted.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA14A.EvidenceIsNotTheEnd where

open import Kics.Base
open import Kics.Runtime
open import CA12A.Layers
open import CA14A.Harmless
open import CA14A.Stable
open import CA14A.Controls

accepted : Settled (layers 1 (start [] wasted))
accepted = failures-only tt wasted-harmless

refused : Settled (layers 1 (start [] wasted))
refused = at-the-end tt
