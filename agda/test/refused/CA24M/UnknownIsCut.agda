{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24M: an unknown verdict is taken for a cut, to save the search that settles it. With
-- one unit of fuel the payment that is refuted at once has the status `exhausted`.
-- expect: UnequalTerms
-- because: exhausted != cut
module CA24M.UnknownIsCut where

open import Kics.Base
open import Kics.Runtime using (Status; exhausted; cut)
open import CA19F.Queries using (weighed-offer)
open import CA20F.Controls using (two)
open import CA20F.Judge using (Verdict; it-is; unknown)
open import CA20F.Use using (none)
open import CA24M.Settle

guessed : Verdict → Status
guessed (it-is s)   = s
guessed (unknown _) = cut

settled : (fuel : Nat) → Status
settled m = snd (snd (ask-again 99 m (as-20F none) weighed-offer [] (two 1 0)))

accepted : settled 0 ≡ guessed (snd (ask-quick-of 99 0 (as-20F none) weighed-offer [] (two 1 0)))
accepted = refl

wrong : settled 1 ≡ guessed (snd (ask-quick-of 99 1 (as-20F none) weighed-offer [] (two 1 0)))
wrong = refl
