{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24I: the blocks that a question for the status has priced aren't kept, so their
-- answers are lost.
-- expect: UnequalTerms
-- because: [] !=
module CA24I.ForgetsPaid where

open import Kics.Base
open import Kics.Runtime using (answers ; search)
open import CA19B.Plan using (tree)
open import CA19B.Controls using (a ; b ; sevens)
open import CA24I.Session
open import CA24I.Controls using (forgets-paid)

asked : Session
asked = snd (ask-status 2 [] (open-session (sevens a b)))

accepted : fst (page 2 [] 9 asked) ≡ answers (search 2 [] (tree (sevens a b)))
accepted = refl

wrong : fst (page 2 [] 9 (forgets-paid asked)) ≡ answers (search 2 [] (tree (sevens a b)))
wrong = refl
