{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13G, part 6. An observer that first reads the whole list, and then observes the
-- value that it got. When is that the same? `eager-agrees`: at each answer that needs
-- a complete list anyway. `eager-within`: it never gives an answer that the observer
-- itself doesn't give. It can lose answers, and it can repeat them (`Cases`).
module CA13G.Eager where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Types
open import Meaning.Demand using (Natᵖ; ⊥ᵖ; zeroᵖ; sucᵖ; wholeᴺ)
open import Link.Follow
open import Link.Read using (demandᴺ)
open import CA9C.Partial using (into-refl)
open import CA13G.Source
open import CA13G.Same
open import CA13G.Observe
open import CA13G.Twice

-- A value as a runtime list: nothing is left to choose.
natᴸ : Nat → Natᴸ
natᴸ zero    = zeroᴸ
natᴸ (suc n) = sucᴸ (natᴸ n)

valueᴸ : List Nat → Listᴸ
valueᴸ []       = nilᴸ
valueᴸ (x ∷ xs) = consᴸ (natᴸ x) (valueᴸ xs)

eager : {R : Set} → Observation R → Listᴸ → Tree R
eager O t = allᴸ t >>=ᵀ λ xs → look O (valueᴸ xs)

------------------------------------------------------------------------
-- The parts of a value

private
  number-part : (x : Nat) → demandᴺ (natᴸ x) (wholeᴺ x) ≡ ret tt
  number-part zero    = refl
  number-part (suc x) = number-part x

  number-only : (x y : Nat) (δ : Decisions) → Derivation δ (demandᴺ (natᴸ x) (wholeᴺ y)) tt → x ≡ y
  number-only zero    zero    δ d = refl
  number-only (suc x) (suc y) δ d = cong suc (number-only x y δ d)

  after-head : {t u : Tree ⊤} (δ : Decisions) → Derivation δ (t >>=ᵀ λ _ → u) tt → Σ Decisions (λ θ → Derivation θ t tt × Σ Decisions λ θ → Derivation θ u tt)
  after-head {t} {u} δ p = let _ , d , q = to (then≅ δ t (λ _ → u)) p in δ , d , _ , q
    where open import CA10G.Sequence using (then≅)

value-part : (xs : List Nat) → demandᴸ (valueᴸ xs) (total xs) ≡ ret tt
value-part []       = refl
value-part (x ∷ xs) = trans (cong (_>>=ᵀ λ _ → demandᴸ (valueᴸ xs) (total xs)) (number-part x)) (value-part xs)

value-only : (xs ys : List Nat) (δ : Decisions) → Derivation δ (demandᴸ (valueᴸ xs) (total ys)) tt → xs ≡ ys
value-only []       []       δ d = refl
value-only (x ∷ xs) (y ∷ ys) δ d = let θ , a , ω , b = after-head {demandᴺ (natᴸ x) (wholeᴺ y)} δ d in
  put (number-only x y θ a) (value-only xs ys ω b)
  where
  put : {x y : Nat} {xs ys : List Nat} → x ≡ y → xs ≡ ys → (x ∷ xs) ≡ (y ∷ ys)
  put refl refl = refl

-- The observer of a prefix is the ordinary function on values.
take : Nat → List Nat → List Nat
take zero    _        = []
take (suc n) []       = []
take (suc n) (x ∷ xs) = x ∷ take n xs

number-read : (x : Nat) → observeNat (natᴸ x) ≡ ret x
number-read zero    = refl
number-read (suc x) = cong (_>>=ᵀ λ n → ret (suc n)) (number-read x)

prefix-takes : (n : Nat) (xs : List Nat) → Σ (UpTo n) λ r → (prefixᴸ n (valueᴸ xs) ≡ ret r) × (shown n r ≡ take n xs)
prefix-takes zero    xs       = tt , refl , refl
prefix-takes (suc n) []       = nothing , refl , refl
prefix-takes (suc n) (x ∷ xs) = let r , e , h = prefix-takes n xs in just (x , r) ,
  trans (cong (_>>=ᵀ λ x → prefixᴸ n (valueᴸ xs) >>=ᵀ λ r → ret (just (x , r))) (number-read x)) (cong (_>>=ᵀ λ r → ret (just (x , r))) e) ,
  cong (x ∷_) h

------------------------------------------------------------------------
-- 1. Where an eager traversal agrees: one to one, and with the same decisions

module _ {R : Set} (O : Observation R) (t : Listᴸ) (r : R) where

  eager-agrees : (ys : List Nat) → needs O r ≡ total ys → (δ : Decisions) → δ ⊢ (eager O t , r) ≋ (look O t , r)
  eager-agrees ys e δ = same-trans (same-then (equals all-of) {k = λ xs → look O (valueᴸ xs)} {m = ret tt} (meets all-of t ys) only-ys at-ys δ)
    (same-trans (dropped (demandᴸ t (total ys)) δ) (subst (λ p → δ ⊢ (demandᴸ t p , tt) ≋ (look O t , r)) e (same-sym (meets O t r δ))))
    where
    only-ys : (δ : Decisions) (xs : List Nat) → Derivation δ (look O (valueᴸ xs)) r → xs ≡ ys
    only-ys δ xs d = value-only xs ys δ (subst (λ p → Derivation δ (demandᴸ (valueᴸ xs) p) tt) e (to (ways (meets O (valueᴸ xs) r δ)) d))
    at-ys : (δ : Decisions) → δ ⊢ (look O (valueᴸ ys) , r) ≋ (ret tt , tt)
    at-ys δ = subst (λ u → δ ⊢ (look O (valueᴸ ys) , r) ≋ (u , tt)) (trans (cong (demandᴸ (valueᴸ ys)) e) (value-part ys)) (meets O (valueᴸ ys) r δ)

-- For a prefix: at every answer that shows the end of the list.
Ended : (n : Nat) → UpTo n → Set
Ended zero    _              = ⊥
Ended (suc n) nothing        = ⊤
Ended (suc n) (just (_ , r)) = Ended n r

ended-total : (n : Nat) (r : UpTo n) → Ended n r → prefixᵖ n r ≡ total (shown n r)
ended-total (suc n) nothing        _ = refl
ended-total (suc n) (just (x , r)) e = cong (consᵖ (wholeᴺ x)) (ended-total n r e)

prefix-agrees : (n : Nat) (t : Listᴸ) (r : UpTo n) → Ended n r → (δ : Decisions) → δ ⊢ (eager (prefix-of n) t , r) ≋ (prefixᴸ n t , r)
prefix-agrees n t r e = eager-agrees (prefix-of n) t r (shown n r) (ended-total n r e)

------------------------------------------------------------------------
-- 2. What holds at every answer

private
  -- A part that a value has is no more than the value.
  number-in : (ω : Decisions) (x : Nat) (p : Natᵖ) → Succeeds ω (demandᴺ (natᴸ x) p) → (wholeᴺ x ⊔ⁿ p) ≡ just (wholeᴺ x)
  number-in ω zero    ⊥ᵖ       e = refl
  number-in ω zero    zeroᵖ    e = refl
  number-in ω zero    (sucᵖ p) e = ⊥-elim (nothing≢just e)
  number-in ω (suc x) ⊥ᵖ       e = refl
  number-in ω (suc x) zeroᵖ    e = ⊥-elim (nothing≢just e)
  number-in ω (suc x) (sucᵖ p) e = cong (λ m → both-parts (λ r _ → sucᵖ r) m (just tt)) (number-in ω x p e)

  value-in : (ω : Decisions) (xs : List Nat) (p : Listᵖ) → Succeeds ω (demandᴸ (valueᴸ xs) p) → (total xs ⊔ˡ p) ≡ just (total xs)
  value-in ω []       hole        e = refl
  value-in ω []       nilᵖ        e = refl
  value-in ω []       (consᵖ _ _) e = ⊥-elim (nothing≢just e)
  value-in ω (x ∷ xs) hole        e = refl
  value-in ω (x ∷ xs) nilᵖ        e = ⊥-elim (nothing≢just e)
  value-in ω (x ∷ xs) (consᵖ p q) e = let _ , a , b = follow-first ω (demandᴺ (natᴸ x) p) _ e in
    two (number-in ω x p a) (value-in ω xs q b)
    where
    two : {m m′ : Maybe Natᵖ} {n n′ : Maybe Listᵖ} → m ≡ m′ → n ≡ n′ → both-parts consᵖ m n ≡ both-parts consᵖ m′ n′
    two refl refl = refl

module _ {R : Set} (O : Observation R) (t : Listᴸ) (r : R) where

  -- An answer of the eager traversal is one of the observation itself, and that one has
  -- decided no more.
  eager-within : (δ : Decisions) (d : Derivation δ (eager O t) r) → Σ (Derivation δ (look O t) r) λ c → Into (final δ (look O t) c) (final δ (eager O t) d)
  eager-within δ d = led δ ω (look O t) (final-keeps δ (eager O t) d) (same-follow (same-sym (meets O t r [])) ω part)
    where
    ω = final δ (eager O t) d
    part : Succeeds ω (demandᴸ t (needs O r))
    part with follow-first ω (allᴸ t) _ (followed δ ω (eager O t) d (into-refl ω))
    ... | xs , a , b = snd (snd (subst (Serves (λ p → Succeeds ω (demandᴸ t p)) (total xs) (needs O r))
      (value-in ω xs (needs O r) (same-follow (meets O (valueᴸ xs) r []) ω b)) (servesˡ ω t (total xs) (needs O r))) (same-follow (meets all-of t xs []) ω a))
