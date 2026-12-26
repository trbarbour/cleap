{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21I, seen from one visible row. If the common literal holds there, the clause asks
-- nothing of the private bits. If it doesn't, the private literal is one condition more. So an
-- alternative with a clause has two multiplicities at most, where CA19D has one.
module CA21I.Visible where

open import Kics.Base
open import Kics.Bag using (each ; to ; ∈-each ; sym ; trans ; cong)
open import CA13H.Language using (Val ; look ; _is_)
open import CA13H.Brute using (sift ; passes ; passes-all ; both-bits ; same) renaming (put to choose)
open import CA15B.Count using (twice^)
open import CA15C.Finite using (size)
open import CA15D.Rows using (map ; above)
open import CA15D.Exact using (rest)
open import CA19D.Spec using (Branch ; branch ; locals ; says ; skip ; completions)
open import CA19D.Counts using (left-open ; copies ; count-copies ; uniform ; look-skip)
open import CA20E.Readout using (counts)
open import CA21I.Count
open import CA21I.Exact using (completions⁺ ; sift-sift)

private variable
  A B : Set

-- The base with the private literal as a condition
own-asked : {j : Nat} (b : Branch j) → Clause (locals b) j → Branch j
own-asked b c = more b (own-is c (if-own c) ∷ [])

-- What the common literal is on a visible row
common-holds : {m j : Nat} → Clause m j → Val j → Bool
common-holds {j = j} c v = passes j (common c is if-common c) v

private
  above-rest : (m : Nat) {j : Nat} (v : Val j) (θ : Val (m + j)) → θ ∈ above m v → rest m j θ ≡ v
  above-rest zero    v θ       (inl e) = sym e
  above-rest (suc m) v (θ , b) i       = let ω , p , q = to (∈-each (above m v) both-bits) i in trans (cong (rest m _) (sym (parent ω q))) (above-rest m v ω p)
    where
    parent : (ω : Val _) → (θ , b) ∈ both-bits ω → ω ≡ θ
    parent ω (inl e)       = cong fst e
    parent ω (inr (inl e)) = cong fst e

  -- Only the members count.
  sift-members : (P Q : A → Bool) (xs : List A) → ((x : A) → x ∈ xs → P x ≡ Q x) → sift P xs ≡ sift Q xs
  sift-members P Q []       h = refl
  sift-members P Q (x ∷ xs) h = trans (cong (λ b → choose b x (sift P xs)) (h x (inl refl))) (cong (choose (Q x) x) (sift-members P Q xs λ y m → h y (inr m)))

  and-true : (a : Bool) → (a && true) ≡ a
  and-true true  = refl
  and-true false = refl

  and-swap : (a b : Bool) → (a && b) ≡ (b && a)
  and-swap true  true  = refl
  and-swap true  false = refl
  and-swap false true  = refl
  and-swap false false = refl

module _ {j : Nat} (b : Branch j) (c : Clause (locals b) j) (v : Val j) where

  private
    m = locals b
    common-at : (θ : Val (m + j)) → θ ∈ above m v → passes (m + j) (common-is c (if-common c)) θ ≡ common-holds c v
    common-at θ i = cong (λ a → same a (if-common c)) (trans (look-skip m θ (common c)) (cong (λ w → look j w (common c)) (above-rest m v θ i)))

  common-true : common-holds c v ≡ true → completions⁺ (loose b (just c)) v ≡ completions b v
  common-true e = trans (sift-sift (holds c) _ (above m v)) (sift-members _ _ (above m v)
    λ θ i → trans (cong (λ s → passes-all (m + j) (says b) θ && (s || passes (m + j) (own-is c (if-own c)) θ)) (trans (common-at θ i) e)) (and-true _))

  common-false : common-holds c v ≡ false → completions⁺ (loose b (just c)) v ≡ completions (own-asked b c) v
  common-false e = trans (sift-sift (holds c) _ (above m v)) (sift-members _ _ (above m v)
    λ θ i → trans (cong (λ s → passes-all (m + j) (says b) θ && (s || passes (m + j) (own-is c (if-own c)) θ)) (trans (common-at θ i) e)) (and-swap (passes-all (m + j) (says b) θ) _))

-- CA19D: no completion, or 2 for each private bit that is left open
none-or-power : {j : Nat} (b : Branch j) (v : Val j) → (size (completions b v) ≡ 0) ⊎ (size (completions b v) ≡ twice^ (left-open b))
none-or-power {j} b v = by (uniform b v)
  where
  listed : size (completions b v) ≡ size (map (rest (locals b) j) (completions b v))
  listed = go (completions b v)
    where
    go : (xs : List (Val (locals b + j))) → size xs ≡ size (map (rest (locals b) j) xs)
    go []       = refl
    go (_ ∷ xs) = cong suc (go xs)
  by : (map (rest (locals b) j) (completions b v) ≡ []) ⊎ (map (rest (locals b) j) (completions b v) ≡ copies (left-open b) v)
     → (size (completions b v) ≡ 0) ⊎ (size (completions b v) ≡ twice^ (left-open b))
  by (inl e) = inl (trans listed (cong size e))
  by (inr e) = inr (trans listed (trans (cong size e) (trans (counts (copies (left-open b) v)) (count-copies (left-open b) v))))

-- With a clause: the visible row itself says which of two powers it is.
two-factors : {j : Nat} (b : Branch j) (c : Clause (locals b) j) (v : Val j) → let number = size (completions⁺ (loose b (just c)) v) in
              (number ≡ 0) ⊎ ((common-holds c v ≡ true) × (number ≡ twice^ (left-open b))) ⊎ ((common-holds c v ≡ false) × (number ≡ twice^ (left-open (own-asked b c))))
two-factors b c v = go (common-holds c v) refl
  where
  number = size (completions⁺ (loose b (just c)) v)
  go : (s : Bool) → common-holds c v ≡ s
     → (number ≡ 0) ⊎ ((common-holds c v ≡ true) × (number ≡ twice^ (left-open b))) ⊎ ((common-holds c v ≡ false) × (number ≡ twice^ (left-open (own-asked b c))))
  go true  e = by (none-or-power b v)
    where
    by : _ → _
    by (inl z) = inl (trans (cong size (common-true b c v e)) z)
    by (inr p) = inr (inl (e , trans (cong size (common-true b c v e)) p))
  go false e = by (none-or-power (own-asked b c) v)
    where
    by : _ → _
    by (inl z) = inl (trans (cong size (common-false b c v e)) z)
    by (inr p) = inr (inr (e , trans (cong size (common-false b c v e)) p))
