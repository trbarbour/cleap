{-# OPTIONS --safe --cubical-compatible #-}

-- The compressed store's certificate with two equal answers exchanged. The outcome and all of
-- CA10A's interface are the same. The theorem holds of the certificate itself, at every
-- position, and its proof is refused for the exchanged one.
-- expect: UnequalTerms
-- because: m != Kics.Bag._≅_.to swap m
module CA19I.Exchanged where

open import CA11J.Controls using (draws)
open import CA11J.RoundsStores using (compressed)
open import CA11J.RoundsStoresCertified using (answers-by-rounds-in)
open import CA19I.Controls
open import CA19I.Stores

accepted : Names (answers-by-rounds-in compressed draws 0 (of 5))
accepted = certified-in compressed draws 0 (of 5)

refused : Names swapped
refused = certified-in compressed draws 0 (of 5)
