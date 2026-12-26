{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23E, the nodes that are looked at. `carry` looks at as many as ranking the row alone
-- at the larger fuel. Selecting first and then ranking looks at the old path once more.
module CA23E.Looks where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice ; decided)
open import CA14C.Program using (Keys ; Bits)
open import CA18D.Word using (Consistent)
open import CA20C.Assign using (Named ; more ; assigned ; assigned-named)
open import CA20C.Partition using (Covers ; CoversC)
open import CA21G.Position
open import CA23E.Carry
open import CA23E.Moved

private variable
  A : Set

module _ (m : Nat) (ws : Keys m) where

  private
    -- The function that a row stands for is the same at the request's keys, whatever was
    -- decided for the others.
    same-bit : (δ₀ δ₁ δ : Decisions) (ρ : Bits m) (i : ID) → Named m ws i → Consistent m δ ws ρ → assigned m ws δ₀ ρ i ≡ assigned m ws δ₁ ρ i
    same-bit δ₀ δ₁ δ ρ i n c = let x , q = assigned-named m ws δ₀ ρ i n in trans q (sym (bit-of m ws δ₁ δ ρ i _ n (more m δ ws ρ i _ x refl c)))

    same-looks  : (δ₀ δ₁ : Decisions) (f : Nat) (δ : Decisions) (t : Tree A) → Covers m ws δ t → (ρ : Bits m) → Consistent m δ ws ρ
                → looks-rank (assigned m ws δ₀ ρ) f δ t ≡ looks-rank (assigned m ws δ₁ ρ) f δ t
    same-looksC : (δ₀ δ₁ : Decisions) (c : Maybe Bool) (f : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → CoversC c m ws δ i l r → (ρ : Bits m) → Consistent m δ ws ρ
                → looks-rankC (assigned m ws δ₀ ρ) c f δ i l r ≡ looks-rankC (assigned m ws δ₁ ρ) c f δ i l r
    same-looks δ₀ δ₁ f δ (ret _)        h ρ c = refl
    same-looks δ₀ δ₁ f δ fail           h ρ c = refl
    same-looks δ₀ δ₁ f δ (choice i l r) h ρ c = cong suc (same-looksC δ₀ δ₁ (decided i δ) f δ i l r h ρ c)
    same-looksC δ₀ δ₁ (just false) f       δ i l r h           ρ c = same-looks δ₀ δ₁ f δ l h ρ c
    same-looksC δ₀ δ₁ (just true)  f       δ i l r h           ρ c = same-looks δ₀ δ₁ f δ r h ρ c
    same-looksC δ₀ δ₁ nothing      zero    δ i l r h           ρ c = refl
    same-looksC δ₀ δ₁ nothing      (suc f) δ i l r (n , p , q) ρ c = trans (by (assigned m ws δ₀ ρ i) refl) (cong (λ b → looks-rank-in (assigned m ws δ₁ ρ) b f δ i l r) (same-bit δ₀ δ₁ δ ρ i n c))
      where
      there : (b : Bool) → assigned m ws δ₀ ρ i ≡ b → Consistent m ((i , b) ∷ δ) ws ρ
      there b e = let x , q = assigned-named m ws δ₀ ρ i n in more m δ ws ρ i b x (trans (sym q) e) c
      by : (b : Bool) → assigned m ws δ₀ ρ i ≡ b → looks-rank-in (assigned m ws δ₀ ρ) b f δ i l r ≡ looks-rank-in (assigned m ws δ₁ ρ) b f δ i l r
      by false e = same-looks δ₀ δ₁ f ((i , false) ∷ δ) l p ρ (there false e)
      by true  e = same-looks δ₀ δ₁ f ((i , true) ∷ δ) r q ρ (there true e)

  -- One ranking at the larger fuel, and nothing for the old path besides
  carry-looks : (f g : Nat) (δ₀ δ : Decisions) (t : Tree A) → Covers m ws δ t → (k : Nat) → (k < block m δ ws) ≡ true
              → looks-carry m ws f g δ t k ≡ looks-rank (assigned m ws δ₀ (fst (place-at m ws f δ t k))) (f + g) δ t
  carry-looks f g δ₀ δ (ret _) h k e = refl
  carry-looks f g δ₀ δ fail    h k e = refl
  carry-looks f g δ₀ δ (choice i l r) h k e = cong suc (go (decided i δ) refl f h)
    where
    go : (c : Maybe Bool) → decided i δ ≡ c → (f : Nat) → CoversC c m ws δ i l r
       → looks-carryC c m ws f g δ i l r k ≡ looks-rankC (assigned m ws δ₀ (fst (place-atC c m ws f δ i l r k))) c (f + g) δ i l r
    go (just false) u f       h           = carry-looks f g δ₀ δ l h k e
    go (just true)  u f       h           = carry-looks f g δ₀ δ r h k e
    go nothing      u zero    h           = same-looksC δ δ₀ nothing g δ i l r h (row-at m δ ws k) (row-consistent m ws {A = Nat} 0 δ fail tt k e)
    go nothing      u (suc f) (n , p , q) = by (k < s) refl
      where
      s = block m ((i , false) ∷ δ) ws
      by : (b : Bool) → (k < s) ≡ b → looks-carry-in b m ws f g δ i l r s k
         ≡ looks-rankC (assigned m ws δ₀ (fst (place-in b m ws f δ i l r s k))) nothing (suc (f + g)) δ i l r
      by true  w = let ρ = fst (place-at m ws f ((i , false) ∷ δ) l k) in trans (carry-looks f g δ₀ _ l p k w)
        (cong (λ b → looks-rank-in (assigned m ws δ₀ ρ) b (f + g) δ i l r) (sym (bit-of m ws δ₀ δ ρ i false n (row-consistent m ws f _ l p k w))))
      by false w = let ρ = fst (place-at m ws f ((i , true) ∷ δ) r (k - s)) ; w′ = rest-below m ws δ i u n k w e in trans (carry-looks f g δ₀ _ r q (k - s) w′)
        (cong (λ b → looks-rank-in (assigned m ws δ₀ ρ) b (f + g) δ i l r) (sym (bit-of m ws δ₀ δ ρ i true n (row-consistent m ws f _ r q (k - s) w′))))

  -- Select at `f`, then rank at `f + g`
  looks-twice : (f g : Nat) → Decisions → Tree A → Nat → Nat
  looks-twice f g δ t k = looks-select m ws f δ t k + looks-rank (assigned m ws δ (fst (place-at m ws f δ t k))) (f + g) δ t

  saved : (f g : Nat) (δ : Decisions) (t : Tree A) → Covers m ws δ t → (k : Nat) → (k < block m δ ws) ≡ true
        → looks-twice f g δ t k ≡ looks-select m ws f δ t k + looks-carry m ws f g δ t k
  saved f g δ t h k e = cong (looks-select m ws f δ t k +_) (sym (carry-looks f g δ δ t h k e))
