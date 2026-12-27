{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26P: the results of the query that pays 9 are packed as a handle for the one that
-- pays 4. The constructor asks for a proof, and there is none (`Controls.wrong-query`).
-- expect: UnequalTerms
-- because: ((4 , zero) ∷
module CA26P.WrongQuery where

open import Kics.Base
open import CA19F.Queries using (wider-offer)
open import CA26P.Controls using (four; kept-for)
open import CA26P.Session

accepted : Handle 99 6 wider-offer [] (four 4 0)
accepted = handle (kept-for 99 6 4) refl

wrong : Handle 99 6 wider-offer [] (four 4 0)
wrong = handle (kept-for 99 6 9) refl
