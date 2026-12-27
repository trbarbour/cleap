{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29B: a handle of step CA26P is one for the default client, and `adopt` makes it one
-- here. It isn't accepted for the improved client.
-- expect: UnequalTerms
-- because: standard != improved of type Policy
module CA29B.EarlierHandle where

open import Kics.Base
open import CA19F.Queries using (wider-offer)
open import CA26P.Controls using (four)
import CA26P.Session as Installed
open import CA29B.Session

earlier : Installed.Handle 99 6 wider-offer [] (four 4 3)
earlier = Installed.open-session 99 6 wider-offer [] (four 4 3)

accepted : Handle standard 99 6 wider-offer [] (four 4 3)
accepted = adopt earlier

wrong : Handle improved 99 6 wider-offer [] (four 4 3)
wrong = adopt earlier
