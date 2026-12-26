{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23K, evidence from the source in the place of the test. CA21N's check reads the source
-- term of `loose` and says yes, for every bound. So its two numbers are never looked at.
module CA23K.Source where

open import Kics.Base
open import Kics.Runtime
open import Meaning.Demand using (∅ ; _▸_ ; Exp ; nat ; _⊗_)
open import CA10F.Workload using (looseᴱ ; triangleᴱ ; independent ; tree)
open import CA13I.Replay using (Trace ; traced)
open import CA19L.Query using (first-number ; second-number)
open import CA20L.Product using (Separate)
open import CA21N.Certified using (Still ; loose-trees)
open import CA21N.Split using (split)
open import CA23K.Bounded

-- For a program with one number as its argument
verdict : Exp (∅ ▸ nat) (nat ⊗ nat) → Bool
verdict e = split 0 e (Still (∅ ▸ nat))

verdicts : (verdict looseᴱ ≡ true) × (verdict triangleᴱ ≡ false)
verdicts = refl , refl

loose-pairs : (looks compares : Nat) (p n : Nat) → Decisions → Outcome (Nat × Nat)
loose-pairs b c p n δ = Pairs.informed (verdict looseᴱ) b c n δ (first-number p) (second-number p)

loose-right : (b c p n : Nat) (δ : Decisions) → loose-pairs b c p n δ ≡ search n δ (tree independent p)
loose-right b c p n δ = informed-search (first-number p) (second-number p) n δ b c (verdict looseᴱ) (λ _ → loose-trees p)

loose-traces : (looks compares : Nat) (p n : Nat) → Decisions → Outcome (Trace (Nat × Nat))
loose-traces b c p n δ = Traces.informed (verdict looseᴱ) b c n δ (first-number p) (second-number p)

loose-traced : (b c p n : Nat) (δ : Decisions) → loose-traces b c p n δ ≡ traced n δ (tree independent p)
loose-traced b c p n δ = informed-traced (first-number p) (second-number p) n δ b c (verdict looseᴱ) (λ _ → loose-trees p)
