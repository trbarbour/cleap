{-# OPTIONS --safe --cubical-compatible #-}

-- A name that is given again after a release gives an answer about another request. In the pool of this step nobody has it any more.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA29I.NamesAgain where

open import Kics.Base
open import CA29I.Controls using (Word ; no ; word ; two ; one-gone ; reused-names)
open import CA29I.Pool

nobody : Word → Bool
nobody (no no-session) = true
nobody _               = false

asked-for-0 : Pool Nat → Word
asked-for-0 P = word (fst (told keep-all (lookup 0 1) (snd (told keep-all (open-new two) P))))

accepted : nobody (asked-for-0 one-gone) ≡ true
accepted = refl

refused : nobody (asked-for-0 (reused-names one-gone)) ≡ true
refused = refl
