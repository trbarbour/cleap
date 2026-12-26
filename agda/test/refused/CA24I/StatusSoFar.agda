{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24I: the status of the blocks that were priced so far, given for that of the whole
-- search. The second block isn't paid.
-- expect: UnequalTerms
-- because: Kics.Runtime.exhausted != Kics.Runtime.cut of type
module CA24I.StatusSoFar where

open import Kics.Base
open import Kics.Runtime using (status ; search)
open import CA19B.Plan using (tree)
open import CA19B.Controls using (a ; b ; sevens)
open import CA24I.Session
open import CA24I.Controls using (so-far)

accepted : fst (ask-status 1 [] (snd (page 1 [] 1 (open-session (sevens a b))))) ≡ status (search 1 [] (tree (sevens a b)))
accepted = refl

wrong : so-far (snd (page 1 [] 1 (open-session (sevens a b)))) ≡ status (search 1 [] (tree (sevens a b)))
wrong = refl
