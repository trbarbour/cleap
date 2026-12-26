{-# OPTIONS --safe --cubical-compatible #-}

-- The same place and the same value, (2 , 0), in sessions with first limits 0 and 4. The
-- compressed store has two origins there.
-- expect: UnequalTerms
-- because: true != false
module CA19I.OtherLimit where

open import Kics.Base
open import Kics.Bag using (sym; trans)
open import CA11J.Controls using (draws)
open import CA11J.RoundsStores using (compressed)
open import CA19I.Controls
open import CA19I.Stores

-- Accepted: place 5 with first limit 4 is the derivation that place 1 has with first limit 0.
accepted : branches (origin compressed draws 0 (of 5) second) ≡ branches (origin compressed draws 4 (of 6) sixth′)
accepted = trans (fst apart) (sym (snd other-limit))

refused : branches (origin compressed draws 0 (of 6) sixth) ≡ branches (origin compressed draws 4 (of 6) sixth′)
refused = trans (fst other-limit) (sym (snd other-limit))
