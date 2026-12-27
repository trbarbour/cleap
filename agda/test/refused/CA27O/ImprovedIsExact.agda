{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27O: the improved mode is claimed to be the installed client without a reason. It
-- tells a status that the installed client doesn't.
-- expect: UnequalTerms
-- because: not-known
module CA27O.ImprovedIsExact where

open import Kics.Base
import CA19F.Client as Client
open import CA19F.Queries using (wider-offer)
open import CA20F.Use using (all-draws; the-sum's)
open import CA25A.Right using (without-reason)
open import CA27O.Controls using (four; with-both)
open import CA27O.Right using (reply)
open import CA27O.Use using (by-index)

accepted : without-reason 99 6 (reply 99 6 by-index with-both wider-offer [] (four 4 2 4 2) all-draws) ≡ Client.ask-quick 99 6 wider-offer [] (four 4 2 4 2)
accepted = refl

wrong : without-reason 99 6 (reply 99 6 by-index with-both wider-offer [] (four 4 2 4 2) the-sum's) ≡ Client.ask-quick 99 6 wider-offer [] (four 4 2 4 2)
wrong = refl
