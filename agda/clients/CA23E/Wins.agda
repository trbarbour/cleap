{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23E, positions among the successful rows only. They follow another law. A row that
-- has won keeps its position among all rows, but its number among the winners grows by the new
-- winners of the halted ends before it. So it can leave any block of the old winners.
module CA23E.Wins where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice ; decided)
open import CA14C.Program using (Keys)
open import CA20C.Ends using (Kind ; won ; lost ; halted ; Goes-on)
open import CA20C.Partition using (Covers ; CoversC)
open import CA21G.Position
open import CA23E.Numbers
open import CA23E.Carry
open import CA23E.Moved
open import CA23E.Block

private variable
  A : Set

------------------------------------------------------------------------
-- 1. The specification: count the winners position by position.

if-won : Kind A → Nat
if-won (won _) = 1
if-won lost    = 0
if-won halted  = 0

count : (Nat → Nat) → Nat → Nat
count h zero    = 0
count h (suc k) = count h k + h k

wins-before : (m : Nat) → Keys m → Nat → Decisions → Tree A → Nat → Nat
wins-before m ws f δ t k = count (λ j → if-won (snd (end-at m ws f δ t j))) k

------------------------------------------------------------------------
-- 2. The same numbers down one path

-- All winners of a tree
winning  : (m : Nat) → Keys m → Nat → Decisions → Tree A → Nat
winningC : Maybe Bool → (m : Nat) → Keys m → Nat → Decisions → ID → Tree A → Tree A → Nat
winning m ws f δ (ret _)        = block m δ ws
winning m ws f δ fail           = 0
winning m ws f δ (choice i l r) = winningC (decided i δ) m ws f δ i l r
winningC (just false) m ws f       δ i l r = winning m ws f δ l
winningC (just true)  m ws f       δ i l r = winning m ws f δ r
winningC nothing      m ws zero    δ i l r = 0
winningC nothing      m ws (suc f) δ i l r = winning m ws f ((i , false) ∷ δ) l + winning m ws f ((i , true) ∷ δ) r

-- The winners before a position
win-index  : (m : Nat) → Keys m → Nat → Decisions → Tree A → Nat → Nat
win-indexC : Maybe Bool → (m : Nat) → Keys m → Nat → Decisions → ID → Tree A → Tree A → Nat → Nat
win-index-in : Bool → (m : Nat) → Keys m → Nat → Decisions → ID → Tree A → Tree A → (size k : Nat) → Nat
win-index m ws f δ (ret _)        k = k
win-index m ws f δ fail           k = 0
win-index m ws f δ (choice i l r) k = win-indexC (decided i δ) m ws f δ i l r k
win-indexC (just false) m ws f       δ i l r k = win-index m ws f δ l k
win-indexC (just true)  m ws f       δ i l r k = win-index m ws f δ r k
win-indexC nothing      m ws zero    δ i l r k = 0
win-indexC nothing      m ws (suc f) δ i l r k = win-index-in (k < block m ((i , false) ∷ δ) ws) m ws f δ i l r (block m ((i , false) ∷ δ) ws) k
win-index-in true  m ws f δ i l r s k = win-index m ws f ((i , false) ∷ δ) l k
win-index-in false m ws f δ i l r s k = winning m ws f ((i , false) ∷ δ) l + win-index m ws f ((i , true) ∷ δ) r (k - s)

-- What `g` more units add: the winners of the ends that were halted
newly  : (m : Nat) → Keys m → (f g : Nat) → Decisions → Tree A → Nat
newlyC : Maybe Bool → (m : Nat) → Keys m → (f g : Nat) → Decisions → ID → Tree A → Tree A → Nat
newly m ws f g δ (ret _)        = 0
newly m ws f g δ fail           = 0
newly m ws f g δ (choice i l r) = newlyC (decided i δ) m ws f g δ i l r
newlyC (just false) m ws f       g δ i l r = newly m ws f g δ l
newlyC (just true)  m ws f       g δ i l r = newly m ws f g δ r
newlyC nothing      m ws zero    g δ i l r = winningC nothing m ws g δ i l r
newlyC nothing      m ws (suc f) g δ i l r = newly m ws f g ((i , false) ∷ δ) l + newly m ws f g ((i , true) ∷ δ) r

-- The same, of the halted ends that stand before a position
gained  : (m : Nat) → Keys m → (f g : Nat) → Decisions → Tree A → Nat → Nat
gainedC : Maybe Bool → (m : Nat) → Keys m → (f g : Nat) → Decisions → ID → Tree A → Tree A → Nat → Nat
gained-in : Bool → (m : Nat) → Keys m → (f g : Nat) → Decisions → ID → Tree A → Tree A → (size k : Nat) → Nat
gained m ws f g δ (ret _)        k = 0
gained m ws f g δ fail           k = 0
gained m ws f g δ (choice i l r) k = gainedC (decided i δ) m ws f g δ i l r k
gainedC (just false) m ws f       g δ i l r k = gained m ws f g δ l k
gainedC (just true)  m ws f       g δ i l r k = gained m ws f g δ r k
gainedC nothing      m ws zero    g δ i l r k = 0
gainedC nothing      m ws (suc f) g δ i l r k = gained-in (k < block m ((i , false) ∷ δ) ws) m ws f g δ i l r (block m ((i , false) ∷ δ) ws) k
gained-in true  m ws f g δ i l r s k = gained m ws f g ((i , false) ∷ δ) l k
gained-in false m ws f g δ i l r s k = newly m ws f g ((i , false) ∷ δ) l + gained m ws f g ((i , true) ∷ δ) r (k - s)

------------------------------------------------------------------------
-- 3. They are the specification's numbers.

private
  count-same : (h h′ : Nat → Nat) (k : Nat) → ((j : Nat) → (j < k) ≡ true → h j ≡ h′ j) → count h k ≡ count h′ k
  count-same h h′ zero    e = refl
  count-same h h′ (suc k) e = plus (count-same h h′ k λ j b → e j (step-below j k b)) (e k (last k))
    where
    last : (k : Nat) → (k < suc k) ≡ true
    last zero    = refl
    last (suc k) = last k
    step-below : (j k : Nat) → (j < k) ≡ true → (j < suc k) ≡ true
    step-below zero    (suc k) b = refl
    step-below (suc j) (suc k) b = step-below j k b

  count-add : (h : Nat → Nat) (s x : Nat) → count h (s + x) ≡ count h s + count (λ j → h (s + j)) x
  count-add h s zero    = trans (cong (count h) (+-zero s)) (sym (+-zero _))
  count-add h s (suc x) = trans (cong (count h) (+-suc s x)) (trans (cong (_+ h (s + x)) (count-add h s x)) (+-assoc (count h s) _ _))

  ones : (k : Nat) → count (λ _ → 1) k ≡ k
  ones zero    = refl
  ones (suc k) = trans (+-comm (count (λ _ → 1) k) 1) (cong suc (ones k))

  zeros : (k : Nat) → count (λ _ → 0) k ≡ 0
  zeros zero    = refl
  zeros (suc k) = trans (+-zero _) (zeros k)

  below-trans : (j k s : Nat) → (j < k) ≡ true → (k < s) ≡ true → (j < s) ≡ true
  below-trans zero    zero    s       () b
  below-trans zero    (suc k) zero    a  ()
  below-trans zero    (suc k) (suc s) a  b = refl
  below-trans (suc j) zero    s       () b
  below-trans (suc j) (suc k) zero    a  ()
  below-trans (suc j) (suc k) (suc s) a  b = below-trans j k s a b

module _ (m : Nat) (ws : Keys m) where

  private
    module Split {A : Set} (f : Nat) (δ : Decisions) (i : ID) (l r : Tree A) where
      s : Nat
      s = block m ((i , false) ∷ δ) ws
      h : Nat → Nat
      h j = if-won (snd (snd (place-in (j < s) m ws f δ i l r s j)))

      left : (k : Nat) → ((j : Nat) → (j < k) ≡ true → (j < s) ≡ true) → count h k ≡ wins-before m ws f ((i , false) ∷ δ) l k
      left k e = count-same h _ k λ j b → cong (λ c → if-won (snd (snd (place-in c m ws f δ i l r s j)))) (e j b)

      right : (x : Nat) → count (λ j → h (s + j)) x ≡ wins-before m ws f ((i , true) ∷ δ) r x
      right x = count-same _ _ x λ j b → trans (cong (λ c → if-won (snd (snd (place-in c m ws f δ i l r s (s + j))))) (not-below s j))
        (cong (λ y → if-won (snd (end-at m ws f ((i , true) ∷ δ) r y))) (minus s j))

      both : (x : Nat) → count h (s + x) ≡ wins-before m ws f ((i , false) ∷ δ) l s + wins-before m ws f ((i , true) ∷ δ) r x
      both x = trans (count-add h s x) (plus (left s λ j b → b) (right x))

  winning-is : (f : Nat) (δ : Decisions) (t : Tree A) → Covers m ws δ t → winning m ws f δ t ≡ wins-before m ws f δ t (block m δ ws)
  winning-is f δ (ret _) h = sym (ones _)
  winning-is f δ fail    h = sym (zeros (block m δ ws))
  winning-is f δ (choice i l r) h = go (decided i δ) refl f h
    where
    go : (c : Maybe Bool) → decided i δ ≡ c → (f : Nat) → CoversC c m ws δ i l r
       → winningC c m ws f δ i l r ≡ count (λ j → if-won (snd (snd (place-atC c m ws f δ i l r j)))) (block m δ ws)
    go (just false) u f       h           = winning-is f δ l h
    go (just true)  u f       h           = winning-is f δ r h
    go nothing      u zero    h           = sym (zeros (block m δ ws))
    go nothing      u (suc f) (n , p , q) = trans (plus (winning-is f _ l p) (winning-is f _ r q)) (trans (sym (both _)) (cong (count h′) (sym (parts m ws δ i u n))))
      where open Split f δ i l r renaming (h to h′)

  win-index-is : (f : Nat) (δ : Decisions) (t : Tree A) → Covers m ws δ t → (k : Nat) → (k < block m δ ws) ≡ true → win-index m ws f δ t k ≡ wins-before m ws f δ t k
  win-index-is f δ (ret _) h k e = sym (ones k)
  win-index-is f δ fail    h k e = sym (zeros k)
  win-index-is f δ (choice i l r) h k e = go (decided i δ) refl f h
    where
    go : (c : Maybe Bool) → decided i δ ≡ c → (f : Nat) → CoversC c m ws δ i l r
       → win-indexC c m ws f δ i l r k ≡ count (λ j → if-won (snd (snd (place-atC c m ws f δ i l r j)))) k
    go (just false) u f       h           = win-index-is f δ l h k e
    go (just true)  u f       h           = win-index-is f δ r h k e
    go nothing      u zero    h           = sym (zeros k)
    go nothing      u (suc f) (n , p , q) = by (k < s) refl
      where
      open Split f δ i l r renaming (h to h′)
      by : (b : Bool) → (k < s) ≡ b → win-index-in b m ws f δ i l r s k ≡ count h′ k
      by true  w = trans (win-index-is f _ l p k w) (sym (left k λ j b → below-trans j k s b w))
      by false w = trans (plus (winning-is f _ l p) (win-index-is f _ r q (k - s) (rest-below m ws δ i u n k w e))) (trans (sym (both (k - s))) (cong (count h′) (over s k w)))

------------------------------------------------------------------------
-- 4. The law for the winners

  winning-more : (f g : Nat) (δ : Decisions) (t : Tree A) → winning m ws (f + g) δ t ≡ winning m ws f δ t + newly m ws f g δ t
  winning-more f g δ (ret _)        = sym (+-zero _)
  winning-more f g δ fail           = refl
  winning-more f g δ (choice i l r) = go (decided i δ) f
    where
    go : (c : Maybe Bool) (f : Nat) → winningC c m ws (f + g) δ i l r ≡ winningC c m ws f δ i l r + newlyC c m ws f g δ i l r
    go (just false) f       = winning-more f g δ l
    go (just true)  f       = winning-more f g δ r
    go nothing      zero    = refl
    go nothing      (suc f) = trans (plus (winning-more f g _ l) (winning-more f g _ r)) (middle (winning m ws f _ l) _ _ _)

  -- At a finished end the number of winners before it grows by what the earlier halted ends win.
  index-more : (f g : Nat) (δ : Decisions) (t : Tree A) (k : Nat) → Goes-on (snd (end-at m ws f δ t k))
             → win-index m ws (f + g) δ t k ≡ win-index m ws f δ t k + gained m ws f g δ t k
  index-more f g δ (ret _)        k o = sym (+-zero k)
  index-more f g δ fail           k o = refl
  index-more f g δ (choice i l r) k o = go (decided i δ) f o
    where
    go : (c : Maybe Bool) (f : Nat) → Goes-on (snd (snd (place-atC c m ws f δ i l r k)))
       → win-indexC c m ws (f + g) δ i l r k ≡ win-indexC c m ws f δ i l r k + gainedC c m ws f g δ i l r k
    go (just false) f       o = index-more f g δ l k o
    go (just true)  f       o = index-more f g δ r k o
    go nothing      zero    ()
    go nothing      (suc f) o = by (k < s) o
      where
      s = block m ((i , false) ∷ δ) ws
      by : (b : Bool) → Goes-on (snd (snd (place-in b m ws f δ i l r s k))) → win-index-in b m ws (f + g) δ i l r s k ≡ win-index-in b m ws f δ i l r s k + gained-in b m ws f g δ i l r s k
      by true  o = index-more f g _ l k o
      by false o = trans (plus (winning-more f g _ l) (index-more f g _ r (k - s) o)) (middle (winning m ws f _ l) _ _ _)

  -- In the words of the specification, for the row's position at the larger fuel
  success-moves : (f g : Nat) (δ : Decisions) (t : Tree A) → Covers m ws δ t → (k : Nat) → (k < block m δ ws) ≡ true → Goes-on (snd (end-at m ws f δ t k))
                → wins-before m ws (f + g) δ t (carry m ws f g δ t k) ≡ wins-before m ws f δ t k + gained m ws f g δ t k
  success-moves f g δ t h k e o = trans (cong (wins-before m ws (f + g) δ t) (finished-stays m ws f g δ t k o))
    (trans (sym (win-index-is (f + g) δ t h k e)) (trans (index-more f g δ t k o) (cong (_+ gained m ws f g δ t k) (win-index-is f δ t h k e))))
