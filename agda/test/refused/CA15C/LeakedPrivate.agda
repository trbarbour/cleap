{-# OPTIONS --safe --cubical-compatible #-}

-- What follows the private part can't mention the private unknown: there are two unknowns there, and it is a third.
-- expect: UnequalTerms
-- because: !=< ⊥
module CA15C.LeakedPrivate where

open import Kics.Base
open import CA13H.Language
open import CA15C.Client
open import CA15C.Booleans

accepted : Script Atoms 2
accepted = some (told (inr (inr (inl tt)) is true) done) done

refused : Script Atoms 2
refused = some done (told (inr (inr (inl tt)) is true) done)
