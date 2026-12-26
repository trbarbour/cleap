{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20E, closed runs of `Kics.Runtime.search` with results written by hand, and
-- wrong ways to count.
module CA20E.Controls where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime using (answers ; status ; exhausted ; cut)
open import CA13H.Language using (Val ; Problem ; _is_)
open import CA13H.Brute using (sift)
open import CA15B.Program using (leaf ; dead ; read ; none ; Partial)
open import CA15B.Link using (Keys ; Distinct)
open import CA15B.Count using (twice^)
open import CA15C.Finite using (size)
open import CA15D.Rows using (map ; above)
open import CA15D.Exact using (rest)
open import CA18H.Lists using (_*_ ; total)
open import CA19C.Positions using (Position)
open import CA19D.Spec using (Search ; Branch ; locals ; completions ; visible ; hidden-row)
open import CA19D.Counts using (left-open ; copies ; count-copies ; uniform)
open import CA19D.Controls using (two ; shows-x ; x-is ; free₀ ; free₂ ; follows₁ ; follows₂ ; forces₁ ; no-way ; ⟪_,_⟫ ; — ; F ; T)
open import CA20E.Count renaming (completions to completions-of)
open import CA20E.Readout
open import CA20E.Fuel

-- Two common bits with their keys: which alternative, and x. The caller sees x.
key : Keys 2
key (inl _)       = []
key (inr (inl _)) = false ∷ []

key-distinct : Distinct 2 key
key-distinct (inl _)       (inl _)       _ = refl
key-distinct (inr (inl _)) (inr (inl _)) _ = refl
key-distinct (inl _)       (inr (inl _)) ()
key-distinct (inr (inl _)) (inl _)       ()

at-fuel : Nat → Problem 1 → Search 2 1 → Nat
at-fuel f cs t = delivered-now 2 1 key f cs t

tags : Nat → Problem 1 → Search 2 1 → List (Partial 2 × Nat)
tags f cs t = by-tag 2 1 cs (answers (runtime 2 1 key f t))

------------------------------------------------------------------------
-- 1. Different numbers of local bits: none, and two that are free

widths : Search 2 1
widths = two free₀ free₂

widths-counted : (tags 1 [] widths ≡ (⟪ F , — ⟫ , 2) ∷ (⟪ T , — ⟫ , 8) ∷ []) × (at-fuel 1 [] widths ≡ 10)
               × (tags 1 (x-is true) widths ≡ (⟪ F , — ⟫ , 1) ∷ (⟪ T , — ⟫ , 4) ∷ []) × (at-fuel 1 (x-is true) widths ≡ 5)
widths-counted = refl , refl , refl , refl

-- The readout, listed: the same numbers
widths-listed : (size (readout-now 2 1 key key-distinct 1 [] widths) ≡ 10) × (size (readout-now 2 1 key key-distinct 1 (x-is true) widths) ≡ 5)
widths-listed = refl , refl

-- What is left without the local bits, and the factors
left : Problem 1 → Search 2 1 → Nat
left cs t = total (λ z → rows-left (without-locals 2 1 cs z)) (answers (runtime 2 1 key 1 t))

factors : Search 2 1 → List Nat
factors t = map own-factor (answers (runtime 2 1 key 1 t))

widths-parts : (left [] widths ≡ 4) × (left (x-is true) widths ≡ 2) × (factors widths ≡ 1 ∷ 4 ∷ [])
widths-parts = refl , refl , refl

-- Wrong: one factor for the whole search. It would have to be 5 / 2.
One-factor : Set
One-factor = Σ Nat λ g → (cs : Problem 1) → at-fuel 1 cs widths ≡ left cs widths * g
no-one-factor : One-factor → ⊥
no-one-factor (g , h) = five g (h (x-is true))
  where
  even : Nat → Bool
  even zero          = true
  even (suc zero)    = false
  even (suc (suc n)) = even n
  shift : (a b : Nat) → even (a + suc (suc b)) ≡ even (a + b)
  shift zero          b = refl
  shift (suc zero)    b = refl
  shift (suc (suc a)) b = shift a b
  doubled : (g : Nat) → even (2 * g) ≡ true
  doubled zero    = refl
  doubled (suc g) = trans (cong even (again g)) (doubled g)
    where
    again : (g : Nat) → 2 * suc g ≡ suc (suc (2 * g))
    again g = cong suc (lift g (g + 0))
      where
      lift : (a b : Nat) → a + suc b ≡ suc (a + b)
      lift zero    b = refl
      lift (suc a) b = cong suc (lift a b)
  five : (g : Nat) → 5 ≡ 2 * g → ⊥
  five g e with trans (cong even e) (doubled g)
  ... | ()

------------------------------------------------------------------------
-- 2. A local bit that a visible one fixes: no factor. Beside a free one: the factor 2.

fixed : (tags 1 [] (two follows₁ follows₂) ≡ (⟪ F , — ⟫ , 2) ∷ (⟪ T , — ⟫ , 4) ∷ []) × (factors (two follows₁ follows₂) ≡ 1 ∷ 2 ∷ [])
      × (size (readout-now 2 1 key key-distinct 1 [] (two follows₁ follows₂)) ≡ 6)
fixed = refl , refl , refl

-- An alternative that also tells something of x loses rows, and one that contradicts
-- itself has none. Their tags stay.
told : (tags 1 [] (two forces₁ no-way) ≡ (⟪ F , — ⟫ , 1) ∷ (⟪ T , — ⟫ , 0) ∷ [])
     × (tags 1 (x-is false) (two forces₁ free₀) ≡ (⟪ F , — ⟫ , 0) ∷ (⟪ T , — ⟫ , 1) ∷ [])
told = refl , refl

------------------------------------------------------------------------
-- 3. Identical returns: two answers with the same value, alternative included. Each one is
-- counted, and what the caller sees can't tell them apart.

same-twice : Search 2 1
same-twice = two free₂ free₂

same-twice-counted : (map snd (answers (runtime 2 1 key 1 same-twice)) ≡ (shows-x , free₂) ∷ (shows-x , free₂) ∷ []) × (tags 1 (x-is true) same-twice ≡ (⟪ F , — ⟫ , 4) ∷ (⟪ T , — ⟫ , 4) ∷ [])
same-twice-counted = refl , refl

-- The values are equal and the positions are not.
Same-value : Set
Same-value = (p q : Position 2 key key-distinct 1 same-twice) → fst p ≡ fst q → p ≡ q
not-by-value : Same-value → ⊥
not-by-value h with cong (λ { (_ , inl _) → true ; (_ , inr _) → false }) (h ((shows-x , free₂) , inl refl) ((shows-x , free₂) , inr (inl refl)) refl)
... | ()

r₀ : Val 1
r₀ = tt , true
r₁ r₂ : Partial 2 × Val 3
r₁ = ⟪ F , — ⟫ , (((tt , false) , true) , true)
r₂ = ⟪ T , — ⟫ , (((tt , true) , true) , true)

-- Not claimed: different visible results, or different rows when the local bits are hidden.
-- Eight completions that are all different, two hidden rows four times each, one result.
seen-alike : (map (visible 2 1) (readout-now 2 1 key key-distinct 1 (x-is true) same-twice) ≡ r₀ ∷ r₀ ∷ r₀ ∷ r₀ ∷ r₀ ∷ r₀ ∷ r₀ ∷ r₀ ∷ [])
           × (map (hidden-row {2} {1}) (readout-now 2 1 key key-distinct 1 (x-is true) same-twice) ≡ r₁ ∷ r₁ ∷ r₁ ∷ r₁ ∷ r₂ ∷ r₂ ∷ r₂ ∷ r₂ ∷ [])
seen-alike = refl , refl

------------------------------------------------------------------------
-- 4. A cut. The left alternative reads x first, and has two free bits after that.

cut-left : Search 2 1
cut-left = read (inl tt) (read (inr (inl tt)) dead (leaf (shows-x , free₂))) (leaf (shows-x , free₀))

by-fuel : (at-fuel 0 [] cut-left ≡ 0) × (at-fuel 1 [] cut-left ≡ 2) × (at-fuel 2 [] cut-left ≡ 6) × (at-fuel 7 [] cut-left ≡ 6)
by-fuel = refl , refl , refl , refl

by-status : (status (runtime 2 1 key 1 cut-left) ≡ cut) × (status (runtime 2 1 key 2 cut-left) ≡ exhausted)
by-status = refl , refl

-- The missing four are owed by the stopped path, and the number is final after that.
owed-by-cut : (owed 2 1 key key-distinct [] cut-left 1 1 ≡ 4) × (eventual 2 1 key key-distinct [] cut-left ≡ 6)
owed-by-cut = refl , refl

-- Wrong: the number at any fuel is the eventual one.
Always-final : Set
Always-final = (f : Nat) (t : Search 2 1) → at-fuel f [] t ≡ eventual 2 1 key key-distinct [] t
not-always-final : Always-final → ⊥
not-always-final h with h 1 cut-left
... | ()

------------------------------------------------------------------------
-- 5. Outside the fragment: `x or y`, with y local. If x is false, y must be true. If x is
-- true, y is free. So the number of completions depends on the visible bit.

either : Val 2 → Bool
either ((_ , x) , y) = x || y

or-numbers : (size (sift either (above 1 {1} (tt , false))) ≡ 1) × (size (sift either (above 1 {1} (tt , true))) ≡ 2)
or-numbers = refl , refl

-- No alternative has these numbers, whatever number of local bits and conditions it has.
no-alternative : (b : Branch 1) → size (completions b (tt , false)) ≡ 1 → size (completions b (tt , true)) ≡ 2 → ⊥
no-alternative b one two′ = apart (trans (sym (power (tt , false) one (λ ()))) (power (tt , true) two′ (λ ())))
  where
  o = left-open b
  apart : 1 ≡ 2 → ⊥
  apart ()
  size-map : {A B : Set} (g : A → B) (xs : List A) → size (map g xs) ≡ size xs
  size-map g []       = refl
  size-map g (_ ∷ xs) = cong suc (size-map g xs)
  -- By `uniform`, a row with any completion has as many as every other such row.
  power : {c : Nat} (v : Val 1) → size (completions b v) ≡ c → (c ≡ 0 → ⊥) → twice^ o ≡ c
  power {c} v e n = by (uniform b v)
    where
    listed : size (map (rest (locals b) 1) (completions b v)) ≡ c
    listed = trans (size-map _ (completions b v)) e
    by : (map (rest (locals b) 1) (completions b v) ≡ []) ⊎ (map (rest (locals b) 1) (completions b v) ≡ copies o v) → twice^ o ≡ c
    by (inl m) = ⊥-elim (n (trans (sym listed) (cong size m)))
    by (inr m) = trans (sym (trans (counts (copies o v)) (count-copies o v))) (trans (sym (cong size m)) listed)
