{-# OPTIONS --safe --cubical-compatible #-}

-- Why the runtime promises a correspondence and not two maps, and why a caller's
-- choices must be apart from the callee's supply.
module Kics.Counting where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Supplies
open import Kics.Examples

------------------------------------------------------------------------
-- A search that merged equal answers

twoWays : Tree Nat
twoWays = choice [] (ret 0) (ret 0)

merged : List Nat
merged = 0 ∷ []

-- It has both maps of the interface that CA1 used,
merged-sound : {v : Nat} → v ∈ merged → Derivation [] twoWays v
merged-sound (inl p) = inl p

merged-complete : {v : Nat} → Derivation [] twoWays v → v ∈ merged
merged-complete (inl p) = inl p
merged-complete (inr p) = inl p

-- and can't have the correspondence that `every` asks for.
merged-refused : ({v : Nat} → v ∈ merged ≅ Derivation [] twoWays v) → ⊥
merged-refused f = distinct (trans (sym (to-from f (inl refl))) (trans (cong (to f) (all-one _ _)) (to-from f (inr refl))))
  where
  one-side : {A : Set} → ((p q : A) → p ≡ q) → (p q : A ⊎ ⊥) → p ≡ q
  one-side u (inl p) (inl q) = cong inl (u p q)
  all-one : (p q : 0 ∈ merged) → p ≡ q
  all-one = one-side (unique _≟_)
  Left : (0 ≡ 0) ⊎ (0 ≡ 0) → Set
  Left (inl _) = ⊤
  Left (inr _) = ⊥
  distinct : inl {A = 0 ≡ 0} {B = 0 ≡ 0} refl ≡ inr refl → ⊥
  distinct e = subst Left e tt

two-ways-counted : answers (search 1 [] twoWays) ≡ 0 ∷ 0 ∷ []
two-ways-counted = refl

------------------------------------------------------------------------
-- A caller whose choice has the identity that the callee allocates.
-- `upTo (1 ⁇ 2)` has the answers 1, 0 and 2, 1, 0.

oneOrTwo : ID → Natᴸ
oneOrTwo i = choiceᴺ i (sucᴸ zeroᴸ) (sucᴸ (sucᴸ zeroᴸ))

apart-ok : answers (search 3 [] (observeNat (upToᴸ (left []) (oneOrTwo (right []))))) ≡ 1 ∷ 0 ∷ 2 ∷ 1 ∷ 0 ∷ []
apart-ok = refl

-- With the premise broken, answers are lost without a sign.
collision : answers (search 3 [] (observeNat (upToᴸ [] (oneOrTwo [])))) ≡ 1 ∷ 1 ∷ 0 ∷ []
collision = refl

-- The premise holds in the first case and fails in the second.
apart-holds : Apart (left []) (observeNat (oneOrTwo (right [])))
apart-holds = apart [] (observeNat (oneOrTwo (right []))) λ { (inl e) → [] , e ; (inr (inl ())) ; (inr (inr ())) }

apart-fails : Apart [] (observeNat (oneOrTwo [])) → ⊥
apart-fails a = a (inl refl) (own [])
