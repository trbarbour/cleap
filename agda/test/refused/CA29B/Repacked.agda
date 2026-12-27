{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29B: what a handle of the default client keeps is packed as a handle of the
-- improved one. The outcomes are the same. The constructor asks for a proof that all is
-- the same, and what is told isn't (`Controls.other-client`).
-- expect: UnequalTerms
-- because: Decided.to-settle
module CA29B.Repacked where

open import Kics.Base
open import CA19F.Queries using (wider-offer)
open import CA26P.Controls using (four)
open import CA29B.Controls using (kept-for)
open import CA29B.Session

accepted : Handle improved 99 6 wider-offer [] (four 4 3)
accepted = handle (kept-for improved 99 6 4) refl

wrong : Handle improved 99 6 wider-offer [] (four 4 3)
wrong = handle (kept-for standard 99 6 4) refl
