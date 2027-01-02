{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38P: a function with the type of `names?` is said to meet the statement about `names?`. Its answers are right, but there is one too many.
-- expect: UnequalTerms
-- because: of type List
module CA38P.TalkativeNames where

open import Kics.Base
open import CA35B.Language using (Condition; names?)
open import CA38P.Statements
open import CA38P.Blocked

always : Condition
always _ _ = true

accepted : listed (names? always 0) ≡ if-it-passes always 0 (passes always 0)
accepted = refl

refused : listed (talkative always 0) ≡ if-it-passes always 0 (passes always 0)
refused = refl
