{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29B: a handle of the default client is used where one of the improved client is
-- asked for. With fuel for all nine keys both clients give the same replies, and it is
-- refused all the same.
-- expect: UnequalTerms
-- because: standard != improved of type Policy
module CA29B.OtherClient where

open import Kics.Base
open import CA19F.Queries using (wider-offer)
open import CA26P.Controls using (four)
open import CA29B.Session

opened : (p : Policy) → Handle p 99 9 wider-offer [] (four 4 3)
opened p = open-session p 99 9 wider-offer [] (four 4 3)

alike : serve (opened standard) (quickly ∷ finally ∷ []) ≡ serve (opened improved) (quickly ∷ finally ∷ [])
alike = refl

accepted : Handle improved 99 9 wider-offer [] (four 4 3)
accepted = opened improved

wrong : Handle improved 99 9 wider-offer [] (four 4 3)
wrong = opened standard
