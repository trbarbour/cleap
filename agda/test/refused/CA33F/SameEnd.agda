{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33F: with the blocks that gain as the choice, dropping doesn't always end with CA32R's upper
-- limit: 28 and not 27. With all earlier blocks the ends agree, as CA33F.Rest proves.
-- expect: UnequalTerms
-- because: 28 != 27 of type Nat
module CA33F.SameEnd where

open import Kics.Base
open import CA30R.Ledger using (highest)
open import CA32D.Many using (all-earlier ; if-gaining)
open import CA33F.Controls

accepted : highest (fst (fst (Run.now-with larger-end all-earlier 35 0))) ≡ highest (fst (Run.before larger-end all-earlier 35))
accepted = refl

refused : highest (fst (fst (Run.now-with larger-end if-gaining 35 0))) ≡ highest (fst (Run.before larger-end if-gaining 35))
refused = refl
