{-# OPTIONS --safe --cubical-compatible #-}

-- A solver that ignores what it is told can't have the law for `tell`: nothing shows that the constraint holds.
-- expect: UnequalTerms
-- because: !=< look 1 ρ (inl tt) ≡ true
module CA15C.ForgottenConstraint where

open import Kics.Base
open import CA13H.Language
open import CA13H.Store using (In; start)
open import CA15C.Signature
open import CA15C.Aged

told-true : (Domain.Store aged 1 → Atom 1 → Domain.Store aged 1) → Set
told-true tell = (ρ : Val 1) → Held 1 ρ (tell (just (start 1)) (inl tt is true)) → Sat 1 ρ (inl tt is true)

accepted : told-true (Domain.tell aged 1)
accepted ρ m = snd (fst (Domain.tell-law aged 1 (just (start 1)) (inl tt is true) ρ) m)

refused : told-true (λ σ c → σ)
refused ρ m = m
