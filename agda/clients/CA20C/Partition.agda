{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20C, the theorems. A word of keys covers a plan if it names every key that the plan
-- can draw while the key is open. Then each assignment completes exactly one end of the
-- search, at every fuel, and both maps keep the row.
module CA20C.Partition where

open import Kics.Base
open import Kics.Bag using (_≅_ ; iso ; to ; from ; from-to ; to-from ; id≅ ; _∘≅_ ; _⊎≅_ ; Σ≅ ; ×≅ ; ∈-++ ; sym ; trans ; cong ; subst)
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Paths using (map-in)
open import CA18D.Word
open import CA19B.Plan
open import CA19B.Table using (follow)
open import CA20C.Ends
open import CA20C.Assign

private variable
  A : Set

------------------------------------------------------------------------
-- Covering, the least that is needed: a key that was decided is never asked for.

Covers  : (m : Nat) → Keys m → Decisions → Tree A → Set
CoversC : Maybe Bool → (m : Nat) → Keys m → Decisions → ID → Tree A → Tree A → Set
Covers m ws δ (ret _)        = ⊤
Covers m ws δ fail           = ⊤
Covers m ws δ (choice i l r) = CoversC (decided i δ) m ws δ i l r
CoversC (just false) m ws δ i l r = Covers m ws δ l
CoversC (just true)  m ws δ i l r = Covers m ws δ r
CoversC nothing      m ws δ i l r = Named m ws i × (Covers m ws ((i , false) ∷ δ) l × Covers m ws ((i , true) ∷ δ) r)

-- What a caller can check on the plan: each key in it is named, or was decided before.
Asks-only : (m : Nat) → Keys m → Decisions → Plan A → Set
Asks-only m ws δ (block n ks gs g) = (x : Var n) → Named m ws (key-at n ks x) ⊎ (shut δ (key-at n ks x) ≡ true)
Asks-only m ws δ (split i p q)     = (Named m ws i ⊎ (shut δ i ≡ true)) × (Asks-only m ws δ p × Asks-only m ws δ q)

private
  All : (m : Nat) → Keys m → Decisions → Tree A → Set
  All m ws δ (ret _)        = ⊤
  All m ws δ fail           = ⊤
  All m ws δ (choice i l r) = (Named m ws i ⊎ (shut δ i ≡ true)) × (All m ws δ l × All m ws δ r)

  still-shut : (i : ID) (b : Bool) (δ : Decisions) (j : ID) → shut δ j ≡ true → shut ((i , b) ∷ δ) j ≡ true
  still-shut i b δ j e = trans (shut-more i b δ j) (or-true (sameID j i) e)
    where
    or-true : (a : Bool) {c : Bool} → c ≡ true → (a || c) ≡ true
    or-true true  e = refl
    or-true false e = e

  all-more : (m : Nat) (ws : Keys m) (δ : Decisions) (i : ID) (b : Bool) (t : Tree A) → All m ws δ t → All m ws ((i , b) ∷ δ) t
  all-more m ws δ i b (ret _)        h             = tt
  all-more m ws δ i b fail           h             = tt
  all-more m ws δ i b (choice j l r) (inl n , h , k) = inl n , all-more m ws δ i b l h , all-more m ws δ i b r k
  all-more m ws δ i b (choice j l r) (inr e , h , k) = inr (still-shut i b δ j e) , all-more m ws δ i b l h , all-more m ws δ i b r k

  all-covers : (m : Nat) (ws : Keys m) (δ : Decisions) (t : Tree A) → All m ws δ t → Covers m ws δ t
  all-covers m ws δ (ret _)        h           = tt
  all-covers m ws δ fail           h           = tt
  all-covers m ws δ (choice i l r) (n , h , k) = go (decided i δ) refl
    where
    go : (c : Maybe Bool) → decided i δ ≡ c → CoversC c m ws δ i l r
    go (just false) u = all-covers m ws δ l h
    go (just true)  u = all-covers m ws δ r k
    go nothing      u = named n , all-covers m ws _ l (all-more m ws δ i false l h) , all-covers m ws _ r (all-more m ws δ i true r k)
      where
      named : Named m ws i ⊎ (shut δ i ≡ true) → Named m ws i
      named (inl n) = n
      named (inr e) with trans (sym (cong known u)) e
      ... | ()

  all-test : (m : Nat) (ws : Keys m) (δ : Decisions) (n : Nat) (gs : Guards n) (ρ : Bits n) (v : A) → All m ws δ (test n gs ρ (ret v))
  all-test m ws δ n []       ρ v = tt
  all-test {A} m ws δ n (g ∷ gs) ρ v = go (check n ρ g)
    where
    go : (b : Bool) → All m ws δ (when b (test n gs ρ (ret v)))
    go true  = all-test m ws δ n gs ρ v
    go false = tt

  all-draw : (m : Nat) (ws : Keys m) (δ : Decisions) (n : Nat) (ks : Keys n) (k : Bits n → Tree A) → ((x : Var n) → Named m ws (key-at n ks x) ⊎ (shut δ (key-at n ks x) ≡ true))
           → ((ρ : Bits n) → All m ws δ (k ρ)) → All m ws δ (draw n ks k)
  all-draw m ws δ zero    _        k h r = r tt
  all-draw m ws δ (suc n) (i , is) k h r = h (inl tt) , all-draw m ws δ n is _ (λ x → h (inr x)) (λ ρ → r (false , ρ)) , all-draw m ws δ n is _ (λ x → h (inr x)) (λ ρ → r (true , ρ))

  all-plan : (m : Nat) (ws : Keys m) (δ : Decisions) (p : Plan A) → Asks-only m ws δ p → All m ws δ (tree p)
  all-plan m ws δ (block n ks gs g) h           = all-draw m ws δ n ks _ h λ ρ → all-test m ws δ n gs ρ (g ρ)
  all-plan m ws δ (split i p q)     (n , h , k) = n , all-plan m ws δ p h , all-plan m ws δ q k

covers : (m : Nat) (ws : Keys m) (δ : Decisions) (p : Plan A) → Asks-only m ws δ p → Covers m ws δ (tree p)
covers m ws δ p h = all-covers m ws δ (tree p) (all-plan m ws δ p h)

------------------------------------------------------------------------
-- 1. The partition, at any fuel

-- The row completes the end: it agrees with the earlier decisions and with the route.
Completes : (m : Nat) → Keys m → Decisions → Route → Bits m → Set
Completes m ws δ r ρ = Consistent m (follow δ r) ws ρ

Completed : (m : Nat) → Keys m → Decisions → List (End A) → Bits m → Set
Completed {A} m ws δ es ρ = Σ (End A) λ e → (e ∈ es) × Completes m ws δ (fst e) ρ

private
  Σ-++ : {B : Set} (P : B → Set) (xs ys : List B) → (Σ B λ e → (e ∈ (xs ++ ys)) × P e) ≅ (Σ B λ e → (e ∈ xs) × P e) ⊎ (Σ B λ e → (e ∈ ys) × P e)
  Σ-++ P xs ys = Σ≅ (λ e → ×≅ (∈-++ xs) id≅) ∘≅ iso
    (λ { (e , inl m , p) → inl (e , m , p) ; (e , inr m , p) → inr (e , m , p) }) (λ { (inl (e , m , p)) → e , inl m , p ; (inr (e , m , p)) → e , inr m , p })
    (λ { (e , inl m , p) → refl ; (e , inr m , p) → refl }) (λ { (inl _) → refl ; (inr _) → refl })

  Σ-map : {B C : Set} (P : C → Set) (g : B → C) (xs : List B) → (Σ B λ e → (e ∈ xs) × P (g e)) ≅ (Σ C λ e → (e ∈ map g xs) × P e)
  Σ-map P g xs = iso {B = Σ _ λ e → (Σ _ λ x → (x ∈ xs) × (g x ≡ e)) × P e} (λ { (x , m , p) → g x , (x , m , refl) , p }) (λ { (_ , (x , m , refl) , p) → x , m , p }) (λ _ → refl) (λ { (_ , (x , m , refl) , p) → refl })
    ∘≅ Σ≅ λ y → ×≅ (inverse (map-in g xs y)) id≅
    where
    inverse : {A B : Set} → A ≅ B → B ≅ A
    inverse f = iso (from f) (to f) (to-from f) (from-to f)

  alone : {B : Set} (P : B → Set) (e : B) → P e ≅ (Σ B λ x → (x ∈ (e ∷ [])) × P x)
  alone P e = iso (λ p → e , inl refl , p) (λ { (_ , inl refl , p) → p }) (λ _ → refl) (λ { (_ , inl refl , p) → refl })

  only : {B : Set} {e x : B} → x ∈ (e ∷ []) → e ≡ x
  only (inl q) = q

module _ (m : Nat) (ws : Keys m) (ρ : Bits m) where

  place  : (f : Nat) (δ : Decisions) (t : Tree A) → Covers m ws δ t → Consistent m δ ws ρ ≅ Completed m ws δ (ends f δ t) ρ
  placeC : (c : Maybe Bool) (f : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → decided i δ ≡ c → CoversC c m ws δ i l r → Consistent m δ ws ρ ≅ Completed m ws δ (endsC c f δ i l r) ρ
  place f δ (ret v)        h = alone _ ([] , won v)
  place f δ fail           h = alone _ ([] , lost)
  place f δ (choice i l r) h = placeC (decided i δ) f δ i l r refl h
  placeC (just false) f       δ i l r u h           = place f δ l h
  placeC (just true)  f       δ i l r u h           = place f δ r h
  placeC nothing      zero    δ i l r u h           = alone _ ([] , halted)
  placeC nothing      (suc f) δ i l r u (n , h , k) = divided m δ ws ρ i u n
    ∘≅ ((place f _ l h ∘≅ Σ-map P (step i false) _) ⊎≅ (place f _ r k ∘≅ Σ-map P (step i true) _))
    ∘≅ inverse (Σ-++ P (map (step i false) (ends f _ l)) (map (step i true) (ends f _ r)))
    where
    P = λ e → Completes m ws δ (fst e) ρ
    inverse : {A B : Set} → A ≅ B → B ≅ A
    inverse f = iso (from f) (to f) (to-from f) (from-to f)

  -- That end is the assignment's own fate, which looks at no other path.
  own  : (δ₀ : Decisions) (f : Nat) (δ : Decisions) (t : Tree A) → Covers m ws δ t → (e : End A) → e ∈ ends f δ t → Completes m ws δ (fst e) ρ → e ≡ fate (assigned m ws δ₀ ρ) f δ t
  ownC : (δ₀ : Decisions) (c : Maybe Bool) (f : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → CoversC c m ws δ i l r
       → (e : End A) → e ∈ endsC c f δ i l r → Completes m ws δ (fst e) ρ → e ≡ fateC (assigned m ws δ₀ ρ) c f δ i l r
  own δ₀ f δ (ret v)        h e q          c = sym (only q)
  own δ₀ f δ fail           h e q          c = sym (only q)
  own δ₀ f δ (choice i l r) h e q          c = ownC δ₀ (decided i δ) f δ i l r h e q c
  ownC δ₀ (just false) f       δ i l r h           e q          c = own δ₀ f δ l h e q c
  ownC δ₀ (just true)  f       δ i l r h           e q          c = own δ₀ f δ r h e q c
  ownC δ₀ nothing      zero    δ i l r h           e q          c = sym (only q)
  ownC δ₀ nothing      (suc f) δ i l r (n , h , k) e q          c = by (∈-++⁻ (map (step i false) (ends f _ l)) q)
    where
    α = assigned m ws δ₀ ρ
    bit-is : (b : Bool) → Consistent m ((i , b) ∷ δ) ws ρ → α i ≡ b
    bit-is b d = let n′ , e = assigned-named m ws δ₀ ρ i n in trans e (drawn-bit m δ ws ρ i b d n′)
    target = step i (α i) (side (α i) (fate α f ((i , false) ∷ δ) l) (fate α f ((i , true) ∷ δ) r))
    turn : (b : Bool) → α i ≡ b → {x : End _} → x ≡ side b (fate α f ((i , false) ∷ δ) l) (fate α f ((i , true) ∷ δ) r) → step i b x ≡ target
    turn b u v = trans (cong (step i b) v) (cong (λ a → step i a (side a (fate α f ((i , false) ∷ δ) l) (fate α f ((i , true) ∷ δ) r))) (sym u))
    on-left : (x : End _) → x ∈ ends f _ l → step i false x ≡ e → e ≡ target
    on-left x j q = trans (sym q) (turn false (bit-is false (from (place f _ l h) (x , j , d))) (own δ₀ f _ l h x j d))
      where d = subst (λ e → Completes m ws δ (fst e) ρ) (sym q) c
    on-right : (x : End _) → x ∈ ends f _ r → step i true x ≡ e → e ≡ target
    on-right x j q = trans (sym q) (turn true (bit-is true (from (place f _ r k) (x , j , d))) (own δ₀ f _ r k x j d))
      where d = subst (λ e → Completes m ws δ (fst e) ρ) (sym q) c
    by : (e ∈ map (step i false) (ends f _ l)) ⊎ (e ∈ map (step i true) (ends f _ r)) → e ≡ target
    by (inl q) = let x , j , u = to (map-in (step i false) (ends f _ l) e) q in on-left x j u
    by (inr q) = let x , j , u = to (map-in (step i true) (ends f _ r) e) q in on-right x j u
