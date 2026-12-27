{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29M, what both accounts together buy: the whole landed record, at one place for each entry
-- and one unit for each node visited, or nothing. Nothing comes only if one account is too small, and the
-- answer says which.
module CA29M.MakingRight where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime
open import CA20L.Priced using (Priced ; priced ; rows ; beside ; gather ; gatherC)
open import CA24N.Reach using (size)
open import CA28M.Work using (visits ; visitsC)
open import CA29M.Making

private variable
  B X : Set

entries : Priced X → Nat
entries r = size (rows r)

-- `p` places and work for `w`, for the record `whole` that takes `c` visits
Bought : (p w : Nat) → Priced X → (c : Nat) → Fate X → Set
Bought p w whole c (fits p′ w′ r) = (r ≡ whole) × ((entries whole + p′ ≡ p) × (c + w′ ≡ w))
Bought p w whole c (no-place w′)  = (suc p ≤ entries whole) × (Σ Nat λ c′ → (c′ + w′ ≡ w) × (c′ ≤ c))
Bought p w whole c (no-work p′)   = (suc w ≤ c) × (Σ Nat λ k → (k + p′ ≡ p) × (k ≤ entries whole))

private
  +-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  +-assoc zero    b c = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)

  +-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
  +-suc zero    b = refl
  +-suc (suc a) b = cong suc (+-suc a b)

  more : (a b c : Nat) → a ≤ b → a ≤ b + c
  more zero    b       c p = tt
  more (suc a) (suc b) c p = more a b c p

  beyond : (a b c : Nat) → b ≤ c → a + b ≤ a + c
  beyond zero    b c p = p
  beyond (suc a) b c p = beyond a b c p

  size-++ : (xs ys : List X) → size (xs ++ ys) ≡ size xs + size ys
  size-++ []       ys = refl
  size-++ (_ ∷ xs) ys = cong suc (size-++ xs ys)

  -- What the second part lacks, both lack together.
  short : (a b total x : Nat) → a + b ≡ total → suc b ≤ x → suc total ≤ a + x
  short a b total x e p = subst (λ t → suc t ≤ a + x) e (subst (_≤ a + x) (+-suc a b) (beyond a (suc b) x p))

  one-visit : {p w : Nat} {whole : Priced X} {c : Nat} (F : Fate X) → Bought p w whole c F → Bought p (suc w) whole (suc c) F
  one-visit (no-place w′)  (l , c′ , e , m) = l , suc c′ , cong suc e , m
  one-visit (no-work p′)   (l , r)          = l , r
  one-visit (fits p′ w′ r) (e , e₁ , e₂)    = e , e₁ , cong suc e₂

  put-bought : (p w : Nat) (x : X) (k : Nat) → Bought p (suc w) (priced ((k , x) ∷ []) k) 1 (put p w (priced ((k , x) ∷ []) k))
  put-bought zero    w x k = tt , 1 , refl , tt
  put-bought (suc p) w x k = refl , refl , refl

  added : {p w p₁ w₁ c d : Nat} (r s : Priced X) → entries r + p₁ ≡ p → c + w₁ ≡ w → (F : Fate X) → Bought p₁ w₁ s d F → Bought p w (beside r s) (c + d) (add r F)
  added {p = p} {w} {p₁} {w₁} {c} {d} r s e e′ (no-place w₂) (l , c′ , q , m) =
    subst (suc p ≤_) (sym (size-++ (rows r) (rows s))) (short (entries r) p₁ p (entries s) e l) , c + c′ , trans (+-assoc c c′ w₂) (trans (cong (c +_) q) e′) , beyond c c′ d m
  added {p = p} {w} {p₁} {w₁} {c} {d} r s e e′ (no-work p₂) (l , k , q , m) =
    short c w₁ w d e′ l , entries r + k , trans (+-assoc (entries r) k p₂) (trans (cong (entries r +_) q) e) , subst (entries r + k ≤_) (sym (size-++ (rows r) (rows s))) (beyond (entries r) k (entries s) m)
  added {c = c} {d} r s e e′ (fits p₂ w₂ .s) (refl , q , q′) =
    refl , trans (cong (_+ p₂) (size-++ (rows r) (rows s))) (trans (+-assoc (entries r) (entries s) p₂) (trans (cong (entries r +_) q) e)) , trans (+-assoc c d w₂) (trans (cong (c +_) q′) e′)

module _ (f : Decisions → B → X) where

  make-bought  : (p w n k : Nat) (own δ : Decisions) (t : Tree B) → Bought p w (gather f n k own δ t) (visits n δ t) (make f p w n k own δ t)
  make-boughtC : (d : Maybe Bool) (p w n k : Nat) (own δ : Decisions) (i : ID) (l r : Tree B) → Bought p w (gatherC f d n k own δ i l r) (visitsC d n δ i l r) (makeC f d p w n k own δ i l r)
  then-bought  : {p w c : Nat} {r : Priced X} (F : Fate X) → Bought p w r c F → (n k : Nat) (own δ : Decisions) (t : Tree B)
               → Bought p w (beside r (gather f n k own δ t)) (c + visits n δ t) (then-make f F n k own δ t)
  make-bought p zero    n k own δ (ret b)        = tt , 0 , refl , tt
  make-bought p zero    n k own δ (choice i l r) = tt , 0 , refl , tt
  make-bought p zero    n k own δ fail           = tt , 0 , refl , tt
  make-bought p (suc w) n k own δ (ret b)        = put-bought p w (f own b) k
  make-bought p (suc w) n k own δ (choice i l r) = one-visit (makeC f (decided i δ) p w n k own δ i l r) (make-boughtC (decided i δ) p w n k own δ i l r)
  make-bought p (suc w) n k own δ fail           = refl , refl , refl
  make-boughtC (just false) p w n       k own δ i l r = make-bought p w n k own δ l
  make-boughtC (just true)  p w n       k own δ i l r = make-bought p w n k own δ r
  make-boughtC nothing      p w zero    k own δ i l r = refl , refl , refl
  make-boughtC nothing      p w (suc n) k own δ i l r =
    then-bought (make f p w n (suc k) ((i , false) ∷ own) ((i , false) ∷ δ) l) (make-bought p w n (suc k) ((i , false) ∷ own) ((i , false) ∷ δ) l) n (suc k) ((i , true) ∷ own) ((i , true) ∷ δ) r
  then-bought {p} {w} {c} {r} (no-place w′) (l , c′ , e , m) n k own δ t =
    subst (suc p ≤_) (sym (size-++ (rows r) _)) (more (suc p) (entries r) _ l) , c′ , e , more c′ c _ m
  then-bought {p} {w} {c} {r} (no-work p′) (l , j , e , m) n k own δ t =
    more (suc w) c _ l , j , e , subst (j ≤_) (sym (size-++ (rows r) _)) (more j (entries r) _ m)
  then-bought {r = r} (fits p₁ w₁ .r) (refl , e , e′) n k own δ t = added r (gather f n k own δ t) e e′ (make f p₁ w₁ n k own δ t) (make-bought p₁ w₁ n k own δ t)

-- So it is finished if both accounts are large enough.
private
  absurd : {Y : Set} → ⊥ → Y
  absurd ()

  not-both : (x y : Nat) → x ≤ y → suc y ≤ x → ⊥
  not-both zero    y       a ()
  not-both (suc x) zero    () b
  not-both (suc x) (suc y) a b = not-both x y a b

finished : {p w : Nat} (r : Priced X) (c : Nat) (F : Fate X) → Bought p w r c F → entries r ≤ p → c ≤ w → Σ Nat λ p′ → Σ Nat λ w′ → F ≡ fits p′ w′ r
finished {p = p} r c (no-place _)     (l , _)    a b = absurd (not-both (entries r) p a l)
finished {w = w} r c (no-work _)      (l , _)    a b = absurd (not-both c w b l)
finished r c (fits p′ w′ s) (e , _) a b = p′ , w′ , cong (fits p′ w′) e
