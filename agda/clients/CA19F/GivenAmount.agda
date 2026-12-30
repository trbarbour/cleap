{-# OPTIONS --safe --cubical-compatible #-}

-- CA19F.Client for whoever has the amount due as a number, and it may be large. Import it in place of CA19F.Client, which
-- stays the default. There the time grows with the amount: 2.6 s at 10^7. Here 10^9 takes 5 ms (doc/reports/REPORT-CA35P.md).
-- Below about 10^5 the two are alike. Large bounds of the draws cost the same in both.
--
--   ask-quick k m o s γ a   the reply of CA19F.Client's `ask-quick k m o s γ`
--   ask k m o s γ a         the outcome of its `ask k m o s γ`
--
-- The one argument more says what the caller knows of the amount.
--
--   number (n , refl)   it is the number n. Agda refuses another one
--   computed            nothing is known, and CA19F.Client answers
--
-- For an offer without a package, `number tt` is the first of these, and the ordinary search answers.
--
-- The functions and proofs are those of step CA35P. Nothing is defined here.
module CA19F.GivenAmount where

open import CA19F.Package public hiding (quick; whole; ask-quick; ask)
open import CA34P.Target public using (Target)
open import CA35P.Skip public using (Amount; number; computed; ask-quick; ask)

-- same-quick, same-outcome:   the values of CA19F.Client, for every offer and either kind of amount
-- answers-right, told-right, outcome-right:   right for the ordinary search, as in CA19F.ClientRight
open import CA35P.Right public using (same-quick; same-outcome; answers-right; told-right; outcome-right)
