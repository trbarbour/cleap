{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18B: a guard whose subtraction stops at zero lets an overpaid sum pass. The
-- reader takes `minus` and nothing that looks like it.
-- expect: UnequalTerms
-- because: Reads (guard-of forgivingᴱ)
module CA18B.ForgivingGuard where

open import Kics.Base
open import CA11H.Workload using (changeᴱ)
open import CA18B.Forgiving using (forgivingᴱ)
open import CA18B.Syntax
open import CA18B.Payment using (the)

accepted : Guard
accepted = the (guard-of changeᴱ) tt

wrong : Guard
wrong = the (guard-of forgivingᴱ) tt
