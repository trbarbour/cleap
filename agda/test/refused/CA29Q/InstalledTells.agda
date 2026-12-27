{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29Q: CA19F.Improved is said to tell a status that only the proposal tells.
-- expect: UnequalTerms
-- because: CA15E.Prune.not-known != it-is cut
module CA29Q.InstalledTells where

open import Kics.Base
open import Kics.Runtime
open import CA15E.Prune using (it-is)
import CA19F.Improved as Improved
open import CA19F.Queries using (change-offer)
open import CA27B.Controls using (three)
open import CA29Q.Proposal

accepted : snd (ask-quick 9 2 change-offer [] (three 9 2 1)) ≡ it-is cut
accepted = refl

refused : snd (Improved.ask-quick 9 2 change-offer [] (three 9 2 1)) ≡ it-is cut
refused = refl
