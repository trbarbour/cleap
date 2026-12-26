{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23E, how far a row can move. The rows of one old end stand together. A row of a
-- finished end keeps its position. A row of a halted end can move, but only inside the
-- positions of that end.
module CA23E.Block where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice ; decided)
open import CA14C.Program using (Keys ; Bits)
open import CA19B.Plan using (Route)
open import CA19B.Table using (follow)
open import CA20C.Ends using (End ; Kind ; won ; lost ; halted ; step ; Goes-on)
open import CA20C.Assign using (Named)
open import CA20C.Partition using (Covers ; CoversC)
open import CA21G.Position
open import CA23E.Numbers
open import CA23E.Carry
open import CA23E.Moved

private variable
  A : Set

-- The old end at a position, and the number of its rows
end-at : (m : Nat) → Keys m → Nat → Decisions → Tree A → Nat → End A
end-at m ws f δ t k = snd (place-at m ws f δ t k)

width : (m : Nat) → Keys m → Nat → Decisions → Tree A → Nat → Nat
width m ws f δ t k = block m (follow δ (fst (end-at m ws f δ t k))) ws

private
  -- At an open key: the side of a position, after a move inside that side
  stays-true  : (s x : Nat) (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → (x < s) ≡ true
             → place-in (x < s) m ws f δ i l r s x ≡ onto i false (place-at m ws f ((i , false) ∷ δ) l x)
  stays-true s x m ws f δ i l r e = cong (λ b → place-in b m ws f δ i l r s x) e

  stays-false : (s x : Nat) (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
              → place-in ((s + x) < s) m ws f δ i l r s (s + x) ≡ onto i true (place-at m ws f ((i , true) ∷ δ) r x)
  stays-false s x m ws f δ i l r = trans (cong (λ b → place-in b m ws f δ i l r s (s + x)) (not-below s x)) (cong (λ y → onto i true (place-at m ws f ((i , true) ∷ δ) r y)) (minus s x))

module _ (m : Nat) (ws : Keys m) where

------------------------------------------------------------------------
-- 1. The rows of one end are the positions from `start` on, `width` of them.

  -- After the block come the rows of the later ends, `later` of them.
  laid : (f : Nat) (δ : Decisions) (t : Tree A) → Covers m ws δ t → (k : Nat) → (k < block m δ ws) ≡ true
       → Σ Nat λ later → start m ws f δ t k + (width m ws f δ t k + later) ≡ block m δ ws
  laid f δ (ret _) h k e = 0 , +-zero _
  laid f δ fail    h k e = 0 , +-zero _
  laid f δ (choice i l r) h k e = go (decided i δ) refl f h
    where
    go : (c : Maybe Bool) → decided i δ ≡ c → (f : Nat) → CoversC c m ws δ i l r
       → Σ Nat λ later → startC c m ws f δ i l r k + (block m (follow δ (fst (snd (place-atC c m ws f δ i l r k)))) ws + later) ≡ block m δ ws
    go (just false) u f       h           = laid f δ l h k e
    go (just true)  u f       h           = laid f δ r h k e
    go nothing      u zero    h           = 0 , +-zero _
    go nothing      u (suc f) (n , p , q) = by (k < s) refl
      where
      s = block m ((i , false) ∷ δ) ws
      by : (b : Bool) → (k < s) ≡ b → Σ Nat λ later → start-in b m ws f δ i l r s k + (block m (follow δ (fst (snd (place-in b m ws f δ i l r s k)))) ws + later) ≡ block m δ ws
      by true  w = let later , a = laid f ((i , false) ∷ δ) l p k w in later + block m ((i , true) ∷ δ) ws
        , trans (cong (start m ws f ((i , false) ∷ δ) l k +_) (sym (+-assoc (width m ws f ((i , false) ∷ δ) l k) later _))) (trans (sym (+-assoc (start m ws f ((i , false) ∷ δ) l k) _ _)) (trans (cong (_+ block m ((i , true) ∷ δ) ws) a) (sym (parts m ws δ i u n))))
      by false w = let later , a = laid f ((i , true) ∷ δ) r q (k - s) (rest-below m ws δ i u n k w e) in later
        , trans (+-assoc s (start m ws f ((i , true) ∷ δ) r (k - s)) _) (trans (cong (s +_) a) (sym (parts m ws δ i u n)))

  -- Each position is in the block of its end.
  own-block : (f : Nat) (δ : Decisions) (t : Tree A) → Covers m ws δ t → (k : Nat) → (k < block m δ ws) ≡ true
            → Σ Nat λ j → (start m ws f δ t k + j ≡ k) × ((j < width m ws f δ t k) ≡ true)
  own-block f δ (ret _) h k e = k , refl , e
  own-block f δ fail    h k e = k , refl , e
  own-block f δ (choice i l r) h k e = go (decided i δ) refl f h
    where
    go : (c : Maybe Bool) → decided i δ ≡ c → (f : Nat) → CoversC c m ws δ i l r
       → Σ Nat λ j → (startC c m ws f δ i l r k + j ≡ k) × ((j < block m (follow δ (fst (snd (place-atC c m ws f δ i l r k)))) ws) ≡ true)
    go (just false) u f       h           = own-block f δ l h k e
    go (just true)  u f       h           = own-block f δ r h k e
    go nothing      u zero    h           = k , refl , e
    go nothing      u (suc f) (n , p , q) = by (k < s) refl
      where
      s = block m ((i , false) ∷ δ) ws
      by : (b : Bool) → (k < s) ≡ b → Σ Nat λ j → (start-in b m ws f δ i l r s k + j ≡ k) × ((j < block m (follow δ (fst (snd (place-in b m ws f δ i l r s k)))) ws) ≡ true)
      by true  w = own-block f ((i , false) ∷ δ) l p k w
      by false w = let j , a , b = own-block f ((i , true) ∷ δ) r q (k - s) (rest-below m ws δ i u n k w e) in j , trans (+-assoc s (start m ws f ((i , true) ∷ δ) r (k - s)) j) (trans (cong (s +_) a) (over s k w)) , b

  -- And the whole block has that end.
  whole-block : (f : Nat) (δ : Decisions) (t : Tree A) → Covers m ws δ t → (k : Nat) → (k < block m δ ws) ≡ true
              → (j : Nat) → (j < width m ws f δ t k) ≡ true → end-at m ws f δ t (start m ws f δ t k + j) ≡ end-at m ws f δ t k
  whole-block f δ (ret _) h k e j b = refl
  whole-block f δ fail    h k e j b = refl
  whole-block f δ (choice i l r) h k e j b = go (decided i δ) refl f h b
    where
    go : (c : Maybe Bool) → decided i δ ≡ c → (f : Nat) → CoversC c m ws δ i l r → (j < block m (follow δ (fst (snd (place-atC c m ws f δ i l r k)))) ws) ≡ true
       → snd (place-atC c m ws f δ i l r (startC c m ws f δ i l r k + j)) ≡ snd (place-atC c m ws f δ i l r k)
    go (just false) u f       h           b = whole-block f δ l h k e j b
    go (just true)  u f       h           b = whole-block f δ r h k e j b
    go nothing      u zero    h           b = refl
    go nothing      u (suc f) (n , p , q) b = by (k < s) refl b
      where
      s = block m ((i , false) ∷ δ) ws
      by : (c : Bool) → (k < s) ≡ c → (j < block m (follow δ (fst (snd (place-in c m ws f δ i l r s k)))) ws) ≡ true
         → snd (place-in ((start-in c m ws f δ i l r s k + j) < s) m ws f δ i l r s (start-in c m ws f δ i l r s k + j)) ≡ snd (place-in c m ws f δ i l r s k)
      by true  w b = trans (cong snd (stays-true s x m ws f δ i l r inside)) (cong (step i false) (whole-block f ((i , false) ∷ δ) l p k w j b))
        where
        x = start m ws f ((i , false) ∷ δ) l k + j
        inside : (x < s) ≡ true
        inside = let later , a = laid f ((i , false) ∷ δ) l p k w in subst (λ y → (x < y) ≡ true) (trans (+-assoc (start m ws f ((i , false) ∷ δ) l k) _ later) a)
          (below-more x (start m ws f ((i , false) ∷ δ) l k + width m ws f ((i , false) ∷ δ) l k) later (trans (below-add (start m ws f ((i , false) ∷ δ) l k) (width m ws f ((i , false) ∷ δ) l k) j) b))
      by false w b = let w′ = rest-below m ws δ i u n k w e ; x = start m ws f ((i , true) ∷ δ) r (k - s) + j in
        trans (cong (λ y → snd (place-in (y < s) m ws f δ i l r s y)) (+-assoc s (start m ws f ((i , true) ∷ δ) r (k - s)) j))
        (trans (cong snd (stays-false s x m ws f δ i l r)) (cong (step i true) (whole-block f ((i , true) ∷ δ) r q (k - s) w′ j b)))

------------------------------------------------------------------------
-- 2. More fuel leaves each position in its block.

  same-end : (f g : Nat) (δ : Decisions) (t : Tree A) → Covers m ws δ t → (k : Nat) → (k < block m δ ws) ≡ true
           → (end-at m ws f δ t (carry m ws f g δ t k) ≡ end-at m ws f δ t k) × (start m ws f δ t (carry m ws f g δ t k) ≡ start m ws f δ t k)
  same-end f g δ (ret _) h k e = refl , refl
  same-end f g δ fail    h k e = refl , refl
  same-end f g δ (choice i l r) h k e = go (decided i δ) refl f h
    where
    go : (c : Maybe Bool) → decided i δ ≡ c → (f : Nat) → CoversC c m ws δ i l r → let k′ = carryC c m ws f g δ i l r k in
         (snd (place-atC c m ws f δ i l r k′) ≡ snd (place-atC c m ws f δ i l r k)) × (startC c m ws f δ i l r k′ ≡ startC c m ws f δ i l r k)
    go (just false) u f       h           = same-end f g δ l h k e
    go (just true)  u f       h           = same-end f g δ r h k e
    go nothing      u zero    h           = refl , refl
    go nothing      u (suc f) (n , p , q) = by (k < s) refl
      where
      s = block m ((i , false) ∷ δ) ws
      by : (b : Bool) → (k < s) ≡ b → let k′ = carry-in b m ws f g δ i l r s k in
           (snd (place-in (k′ < s) m ws f δ i l r s k′) ≡ snd (place-in b m ws f δ i l r s k)) × (start-in (k′ < s) m ws f δ i l r s k′ ≡ start-in b m ws f δ i l r s k)
      by true  w = let w′ = carry-below m ws f g ((i , false) ∷ δ) l p k w ; a , b = same-end f g ((i , false) ∷ δ) l p k w in
        trans (cong (λ c → snd (place-in c m ws f δ i l r s (carry m ws f g ((i , false) ∷ δ) l k))) w′) (cong (step i false) a)
        , trans (cong (λ c → start-in c m ws f δ i l r s (carry m ws f g ((i , false) ∷ δ) l k)) w′) b
      by false w = let w′ = rest-below m ws δ i u n k w e ; x = carry m ws f g ((i , true) ∷ δ) r (k - s) ; a , b = same-end f g ((i , true) ∷ δ) r q (k - s) w′ in
        trans (cong snd (stays-false s x m ws f δ i l r)) (cong (step i true) a)
        , trans (cong (λ c → start-in c m ws f δ i l r s (s + x)) (not-below s x)) (trans (cong (λ y → s + start m ws f ((i , true) ∷ δ) r y) (minus s x)) (cong (s +_) b))

  -- As numbers: the new position is one of the old end's own.
  stays-inside : (f g : Nat) (δ : Decisions) (t : Tree A) → Covers m ws δ t → (k : Nat) → (k < block m δ ws) ≡ true
               → Σ Nat λ j → (start m ws f δ t k + j ≡ carry m ws f g δ t k) × ((j < width m ws f δ t k) ≡ true)
  stays-inside f g δ t h k e = let j , a , b = own-block f δ t h _ (carry-below m ws f g δ t h k e) ; p , q = same-end f g δ t h k e in
    j , trans (cong (_+ j) (sym q)) a , subst (λ (x : End _) → (j < block m (follow δ (fst x)) ws) ≡ true) p b

  -- A row of a finished end doesn't move. No coverage is needed.
  finished-stays : (f g : Nat) (δ : Decisions) (t : Tree A) (k : Nat) → Goes-on (snd (end-at m ws f δ t k)) → carry m ws f g δ t k ≡ k
  finished-stays f g δ (ret _) k o = refl
  finished-stays f g δ fail    k o = refl
  finished-stays f g δ (choice i l r) k o = go (decided i δ) f o
    where
    go : (c : Maybe Bool) (f : Nat) → Goes-on (snd (snd (place-atC c m ws f δ i l r k))) → carryC c m ws f g δ i l r k ≡ k
    go (just false) f       o = finished-stays f g δ l k o
    go (just true)  f       o = finished-stays f g δ r k o
    go nothing      zero    ()
    go nothing      (suc f) o = by (k < s) refl o
      where
      s = block m ((i , false) ∷ δ) ws
      by : (b : Bool) → (k < s) ≡ b → Goes-on (snd (snd (place-in b m ws f δ i l r s k))) → carry-in b m ws f g δ i l r s k ≡ k
      by true  w o = finished-stays f g ((i , false) ∷ δ) l k o
      by false w o = trans (cong (s +_) (finished-stays f g ((i , true) ∷ δ) r (k - s) o)) (over s k w)

  -- So a row that moves was halted.
  mover-halted : (f g : Nat) (δ : Decisions) (t : Tree A) (k : Nat) → (carry m ws f g δ t k ≡ k → ⊥) → snd (end-at m ws f δ t k) ≡ halted
  mover-halted f g δ t k n = of (snd (end-at m ws f δ t k)) refl
    where
    of : (c : Kind _) → snd (end-at m ws f δ t k) ≡ c → c ≡ halted
    of (won v) q = ⊥-elim (n (finished-stays f g δ t k (subst Goes-on (sym q) tt)))
    of lost    q = ⊥-elim (n (finished-stays f g δ t k (subst Goes-on (sym q) tt)))
    of halted  q = refl
