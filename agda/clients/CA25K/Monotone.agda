{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25K, which differences stay when the budget grows. Two pages that differ can become
-- equal again (CA25K.Controls), so page equality is not monotone. But
--
--   `notes-stay`   notes that differ for i transitions differ for all larger budgets;
--   `clash-stays`  so do two pages with different answers at the same position.
module CA25K.Monotone where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime
open import CA11J.Rounds using (_answers-within_)
open import CA11J.RoundsStores using (Keeping; SessionIn)
open import CA23C.Trace using (Trace; ended; going; silent; yields; up-to; read; found)
open import CA24C.Observed using (notes)
open import CA25K.Probing
open import CA25K.Reading

private variable
  A : Set

-- Different answers at one position.
Clash : List A → List A → Set
Clash []       ws       = ⊥
Clash (v ∷ vs) []       = ⊥
Clash (v ∷ vs) (w ∷ ws) = (v ≡ w → ⊥) ⊎ Clash vs ws

clash-differs : (vs ws : List A) → Clash vs ws → vs ≡ ws → ⊥
clash-differs (v ∷ vs) (w ∷ ws) (inl n) e = n (cong (λ { [] → v ; (x ∷ _) → x }) e)
clash-differs (v ∷ vs) (w ∷ ws) (inr c) e = clash-differs vs ws c (cong (λ { [] → [] ; (_ ∷ xs) → xs }) e)

private
  -- One list begins another.
  Begins : List A → List A → Set
  Begins []       ws       = ⊤
  Begins (v ∷ vs) []       = ⊥
  Begins (v ∷ vs) (w ∷ ws) = (v ≡ w) × Begins vs ws

  begins : (k k′ i i′ : Nat) (t : Trace A) → k ≤ k′ → i ≤ i′ → Begins (found (read k i t)) (found (read k′ i′ t))
  begins zero    k′       i       i′       t            p q = tt
  begins (suc k) (suc k′) zero    i′       t            p q = tt
  begins (suc k) (suc k′) (suc i) (suc i′) ended        p q = tt
  begins (suc k) (suc k′) (suc i) (suc i′) going        p q = tt
  begins (suc k) (suc k′) (suc i) (suc i′) (silent t)   p q = begins (suc k) (suc k′) i i′ t p q
  begins (suc k) (suc k′) (suc i) (suc i′) (yields v t) p q = refl , begins k k′ i i′ t p q

  extend : (vs vs′ ws ws′ : List A) → Begins vs vs′ → Begins ws ws′ → Clash vs ws → Clash vs′ ws′
  extend (v ∷ vs) (v′ ∷ vs′) (w ∷ ws) (w′ ∷ ws′) (e , b) (e′ , b′) (inl n) = inl λ r → n (trans e (trans r (sym e′)))
  extend (v ∷ vs) (v′ ∷ vs′) (w ∷ ws) (w′ ∷ ws′) (e , b) (e′ , b′) (inr c) = inr (extend vs vs′ ws ws′ b b′ c)
  extend []       vs′        ws       ws′        b       b′        ()
  extend (v ∷ vs) vs′        []       ws′        b       b′        ()
  extend (v ∷ vs) []         (w ∷ ws) ws′        ()      b′        c
  extend (v ∷ vs) (v′ ∷ vs′) (w ∷ ws) []         b       ()        c

  clash-by : {vs vs′ ws ws′ : List A} → vs ≡ vs′ → ws ≡ ws′ → Clash vs ws → Clash vs′ ws′
  clash-by refl refl c = c

module _ (h h′ : Keeping) (x : SessionIn h A) (y : SessionIn h′ A) (i j : Nat) (p : i ≤ j) where

  notes-stay : (notes h i x ≡ notes h′ i y → ⊥) → notes h j x ≡ notes h′ j y → ⊥
  notes-stay n e = n (trans (sym (notes-shorter h i j x p)) (trans (cong (up-to i) e) (notes-shorter h′ i j y p)))

  clash-stays : Clash (fst (look h (i answers-within i) x)) (fst (look h′ (i answers-within i) y)) → Clash (fst (look h (j answers-within j) x)) (fst (look h′ (j answers-within j) y))
  clash-stays c = clash-by (sym (page h x j (≤-refl j))) (sym (page h′ y j (≤-refl j)))
    (extend _ _ _ _ (begins i j i j (notes h j x) p p) (begins i j i j (notes h′ j y) p p) (clash-by (page h x i p) (page h′ y i p) c))
    where
    page : (h : Keeping) (x : SessionIn h A) (b : Nat) → b ≤ j → fst (look h (b answers-within b) x) ≡ found (read b b (notes h j x))
    page h x b l = cong fst (look-is h j b b x l)
