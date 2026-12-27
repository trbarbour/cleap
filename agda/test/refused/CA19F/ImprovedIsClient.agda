{-# OPTIONS --safe --cubical-compatible #-}

-- A user of CA19F.Improved who claims that its quick reply is CA19F.Client's. The answers
-- are, but it can tell a status that the other one doesn't.
-- expect: UnequalTerms
-- because: not-known
module CA19F.ImprovedIsClient where

open import Kics.Base
import CA19F.Client as Client
import CA19F.Improved as Improved
open import CA19F.Both using (wide)
open import CA19F.Queries using (wider-offer)

accepted : Improved.ask 99 6 wider-offer [] (wide 4 3 4 2) ≡ Client.ask 99 6 wider-offer [] (wide 4 3 4 2)
accepted = refl

wrong : Improved.ask-quick 99 6 wider-offer [] (wide 4 3 4 2) ≡ Client.ask-quick 99 6 wider-offer [] (wide 4 3 4 2)
wrong = refl
