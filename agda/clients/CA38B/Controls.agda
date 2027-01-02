{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38B, closed cases, each computed by Agda. No other module imports this one.
module CA38B.Controls where

open import Kics.Base
open import CA28O.Way using (all-on)
open import CA31A.Stock using (yes; no)
open import CA34A.Asked using (x-is; y-below-x)
open import CA35B.Language
open import CA35Q.Caller using (Reply; complete; incomplete; unsupported)
open import CA36B.Guard using (target-only)
open import CA37Q.Caller using (Strategy; ordinary; solving)
open import CA38B.Caller
open import CA38B.Fast
open import CA38B.Small

-- "(x , y) isn't (1 , 0) and isn't (2 , 2)", x up to 2. CA37Q refuses it.
apart-pairs the-other-order : Request
apart-pairs     = not-both 1 0 ∷ not-both 2 2 ∷ []
the-other-order = not-both 2 2 ∷ not-both 1 0 ∷ []

-- Two guards, and no names beside them
both-needed : quick-two (meant apart-pairs) 2 ≡ just (two 1 0 2 2 [])
both-needed = refl

-- With x up to 1 nothing needs a second guard, and with x up to 2 eight of 64 conditions do.
count : Need → Nat
count two-guards = 1
count _          = 0

sum : (Bool → Nat) → Nat
sum f = f true + f false

eight : sum (λ a → sum λ c → sum λ d → sum λ e → sum λ f → sum λ g → count (need (values a c d e f g) 2)) ≡ 8
eight = refl

user : Strategy → (r : Request) (b t c fuel : Nat) → Reply
user = ask-by 9 all-on []

replies : (user ordinary apart-pairs 2 4 0 9 ≡ complete ((2 , 0) ∷ [])) × (user (solving target-only) apart-pairs 2 4 0 9 ≡ complete ((2 , 0) ∷ []))
        × (user ordinary apart-pairs 2 7 0 9 ≡ complete [])
replies = refl , refl , refl

-- Another way to say it, the same guard twice, and a contradiction
presentations : (user ordinary the-other-order 2 4 0 9 ≡ user ordinary apart-pairs 2 4 0 9) × (user ordinary (not-both 1 0 ∷ apart-pairs) 2 4 0 9 ≡ user ordinary apart-pairs 2 4 0 9)
              × (user ordinary (x-equals 0 ∷ x-equals 1 ∷ apart-pairs) 2 4 0 9 ≡ complete [])
presentations = refl , refl , refl

-- A cut is a cut with either search.
cut-off : (user ordinary apart-pairs 2 7 1 2 ≡ incomplete []) × (user (solving target-only) apart-pairs 2 7 1 2 ≡ incomplete [])
cut-off = refl , refl

-- "y isn't 1" has four pairs to take out with x up to 4, and that is too much.
still-more : user ordinary (y-differs 1 ∷ []) 4 7 0 20 ≡ unsupported
still-more = refl
