{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36Q, closed cases, each computed by Agda. `user` is the caller of this step, with the solver and
-- the exclusion, `ordinary` CA36A's with the ordinary search for a guard, `before` CA35Q's.
module CA36Q.Controls where

open import Kics.Base
open import CA28O.Way using (all-on)
open import CA35B.Language
open import CA35Q.Caller using (Reply; complete; incomplete; unsupported) renaming (ask to ask-first)
open import CA36A.Caller renaming (ask to ask-ordinary)
open import CA36B.Guard using (when-known)
open import CA36Q.Caller using (ask)

user ordinary before : (r : Request) (b t c fuel : Nat) → Reply
user     = ask when-known 9 all-on []
ordinary = ask-ordinary 9 all-on []
before   = ask-first 9 all-on []

------------------------------------------------------------------------
-- 1. Supported before, by names and by a guard

by-names-only : (before (x-differs 1 ∷ []) 2 3 0 9 ≡ complete ((2 , 0) ∷ [])) × (user (x-differs 1 ∷ []) 2 3 0 9 ≡ complete ((2 , 0) ∷ []))
by-names-only = refl , refl

first-guard : (before (not-both 1 1 ∷ not-both 2 1 ∷ []) 2 7 0 9 ≡ complete ((4 , 0) ∷ [])) × (user (not-both 1 1 ∷ not-both 2 1 ∷ []) 2 7 0 9 ≡ complete ((4 , 0) ∷ []))
first-guard = refl , refl

------------------------------------------------------------------------
-- 2. New: another exclusion than the first, copies, and a contradiction that one guard completes

another-guard : (before (not-both 2 1 ∷ not-both 1 1 ∷ []) 2 7 0 9 ≡ unsupported) × (user (not-both 2 1 ∷ not-both 1 1 ∷ []) 2 7 0 9 ≡ complete ((4 , 0) ∷ []))
              × (user (not-both 2 1 ∷ not-both 1 1 ∷ []) 2 4 0 9 ≡ complete [])
another-guard = refl , refl , refl

copies : (before (not-both 1 1 ∷ not-both 1 1 ∷ []) 2 7 0 9 ≡ unsupported) × (user (not-both 1 1 ∷ not-both 1 1 ∷ []) 2 7 0 9 ≡ complete ((4 , 0) ∷ []))
copies = refl , refl

guarded-away : (before (x-equals 2 ∷ y-equals 2 ∷ not-both 1 0 ∷ not-both 2 2 ∷ []) 2 7 0 9 ≡ unsupported) × (user (x-equals 2 ∷ y-equals 2 ∷ not-both 1 0 ∷ not-both 2 2 ∷ []) 2 7 0 9 ≡ complete [])
guarded-away = refl , refl

------------------------------------------------------------------------
-- 3. Still unsupported: two branches with an exclusion each, and a contradiction without one

still-refused : (user (not-both 1 0 ∷ not-both 2 2 ∷ []) 2 7 0 9 ≡ unsupported) × (user (x-equals 1 ∷ x-equals 2 ∷ []) 2 4 0 9 ≡ unsupported)
still-refused = refl , refl

------------------------------------------------------------------------
-- 4. Little fuel. The reply is that of the ordinary search, where the solver could already tell more.

little-fuel : (user (not-both 2 1 ∷ not-both 1 1 ∷ []) 2 7 1 3 ≡ incomplete ((4 , 0) ∷ [])) × (ordinary (not-both 2 1 ∷ not-both 1 1 ∷ []) 2 7 1 3 ≡ incomplete ((4 , 0) ∷ []))
little-fuel = refl , refl
