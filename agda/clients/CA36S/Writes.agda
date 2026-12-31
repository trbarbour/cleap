{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36S, what an answer leaves as it was. If a list of members doesn't have all members of a question, the answer changes nothing that
-- CA36D reads for this list: neither its regions nor their ledgers nor their limits. And a pair that was apart stays apart.

module CA36S.Writes where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import CA13D.Arithmetic using (choose)
open import CA13H.Language using (Var)
open import CA15C.Finite using (size)
open import CA29D.Forest using (Family ; at)
open import CA30E.Grow using (each ; same)
open import CA30R.Ledger
open import CA30R.Spend using (pair ; triple)
open import CA32D.Many using (Choice)
open import CA32P.Escape using (Order ; other-orders)
open import CA34H.Cliques using (apart)
open import CA33D.Classes using (is-zero)
open import CA35K.Record using (store)
open import CA36D.Regions
open import CA36S.Kept
open import CA36S.Mixed using (cong₂)

private variable
  X Y : Set
  m n : Nat

------------------------------------------------------------------------
-- 1. One cell is changed

private
  at-changed : (f : X → X) (F : Family X n) (i j : Var n) → at (change f F i) j ≡ choose (same i j) (f (at F j)) (at F j)
  at-changed {n = suc n} f (F , x) (inl _) (inl _) = refl
  at-changed {n = suc n} f (F , x) (inl _) (inr j) = refl
  at-changed {n = suc n} f (F , x) (inr i) (inl _) = refl
  at-changed {n = suc n} f (F , x) (inr i) (inr j) = at-changed f F i j

  look-changed : (f : Cell n → Cell n) (t : Ledger n) (a b x y : Var n) → look (change-cell f t a b) x y ≡ choose (same a x) (choose (same b y) (f (look t x y)) (look t x y)) (look t x y)
  look-changed f t a b x y = trans (cong (λ row → at row y) (at-changed (λ row → change f row b) t a x)) (by (same a x))
    where
    by : (p : Bool) → at (choose p (change f (at t x) b) (at t x)) y ≡ choose p (choose (same b y) (f (look t x y)) (look t x y)) (look t x y)
    by true  = at-changed f (at t x) b y
    by false = refl

  same-eq : (a b : Var n) → same a b ≡ true → a ≡ b
  same-eq {suc n} (inl _) (inl _) e = refl
  same-eq {suc n} (inl _) (inr _) ()
  same-eq {suc n} (inr _) (inl _) ()
  same-eq {suc n} (inr a) (inr b) e = cong inr (same-eq a b e)

  differ : {A : Set} {b : Bool} → b ≡ true → b ≡ false → A
  differ refl ()

  -- What holds of the cell before and after the change, holds of the new ledger. The change is only looked at if this is the cell.
  changed : (P : Cell n → Set) (f : Cell n → Cell n) (t : Ledger n) (a b x y : Var n) → P (look t x y) → (a ≡ x → b ≡ y → P (f (look t x y))) → P (look (change-cell f t a b) x y)
  changed P f t a b x y h g = subst P (sym (look-changed f t a b x y)) (by (same a x) (same b y) refl refl)
    where
    by : (p q : Bool) → same a x ≡ p → same b y ≡ q → P (choose p (choose q (f (look t x y)) (look t x y)) (look t x y))
    by true  true  d e = g (same-eq a x d) (same-eq b y e)
    by true  false _ _ = h
    by false _     _ _ = h

------------------------------------------------------------------------
-- 2. The same for these members

-- All members of a region are in the list.
Within : List (Var n) → Family (Var n) m → Set
Within {m = m} ms ps = (i : Var m) → is-in ms (at ps i) ≡ true

record On (t u : Ledger n) (ms : List (Var n)) : Set where
  constructor on
  field
    same-cut : {m : Nat} (ps : Family (Var n) m) → Within ms ps → (x y : Var n) → is-in ms x ≡ true → is-in ms y ≡ true → cut t ps (look u x y) ≡ cut t ps (look t x y)
open On

on-same : (t : Ledger n) (ms : List (Var n)) → On t t ms
on-same t ms = on λ _ _ _ _ _ _ → refl

private
  -- The first argument of CA36D's `cut` isn't used.
  inside-free : (t u : Ledger n) (ps : Family (Var n) m) (ts : List (Var n × Nat)) → inside t ps ts ≡ inside u ps ts
  inside-free t u ps []             = refl
  inside-free t u ps ((a , v) ∷ ts) = cong (renamed (place-in ps a) v) (inside-free t u ps ts)

  cut-free : (t u : Ledger n) (ps : Family (Var n) m) (c : Cell n) → cut t ps c ≡ cut u ps c
  cut-free t u ps c = cong (cell (low c) (high c)) (inside-free t u ps (thirds c))

on-then : {t u w : Ledger n} {ms : List (Var n)} → On t u ms → On u w ms → On t w ms
on-then {t = t} {u} {w} f g = on λ ps h x y i j → trans (trans (cut-free t u ps (look w x y)) (trans (same-cut g ps h x y i j) (cut-free u t ps (look u x y)))) (same-cut f ps h x y i j)

-- What was apart is apart.
Still : Ledger n → Ledger n → Set
Still {n} t u = (x y : Var n) → apart t x y ≡ true → apart u x y ≡ true

------------------------------------------------------------------------
-- 3. An answer for a pair, and one for a triple

private
  -- Not all of them are there, but they are.
  not-both : (ms : List (Var n)) {a b x y : Var n} {A : Set} → choose (is-in ms a) (is-in ms b) false ≡ false → a ≡ x → b ≡ y → is-in ms x ≡ true → is-in ms y ≡ true → A
  not-both ms h refl refl i j = differ (trans (cong₂ (λ p q → choose p q false) i j) refl) h

  third-missing : (p q r : Bool) → choose p (choose q r false) false ≡ false → q ≡ true → r ≡ true → p ≡ false
  third-missing true  q r h refl refl = h
  third-missing false q r h _    _    = refl

  no-place : (ms : List (Var n)) (ps : Family (Var n) m) (a : Var n) → Within ms ps → is-in ms a ≡ false → place-in ps a ≡ nothing
  no-place {m = zero}  ms _        a h e = refl
  no-place {m = suc m} ms (ps , p) a h e = by (same a p) refl
    where
    by : (d : Bool) → same a p ≡ d → choose d (just (inl tt)) (one-further (place-in ps a)) ≡ nothing
    by true  s = differ (subst (λ x → is-in ms x ≡ true) (sym (same-eq a p s)) (h (inl tt))) e
    by false _ = cong one-further (no-place ms ps a (λ i → h (inr i)) e)

module _ (t : Ledger n) (a b : Var n) (v : Nat) where
  private
    exact : Cell n → Cell n
    exact c = cell v v (thirds c)

  pair-elsewhere : (ms : List (Var n)) → has-all ms (pair a b) ≡ false → On t (pair-solved t a b v) ms
  pair-elsewhere ms h = on λ ps w x y i j →
    changed (λ c → cut t ps c ≡ cut t ps (look t x y)) exact (change-cell exact t a b) b a x y
      (changed (λ c → cut t ps c ≡ cut t ps (look t x y)) exact t a b x y refl (λ d e → not-both ms h d e i j))
      (λ d e → not-both ms h e d j i)

  -- For an open pair
  pair-still : apart t a b ≡ false → apart t b a ≡ false → Still t (pair-solved t a b v)
  pair-still h k x y e =
    changed (λ c → is-zero (high c) ≡ true) exact (change-cell exact t a b) b a x y
      (changed (λ c → is-zero (high c) ≡ true) exact t a b x y e (λ { refl refl → differ e h }))
      (λ { refl refl → differ e k })

module _ (t : Ledger n) (a b c : Var n) (v : Nat) where

  triple-elsewhere : (ms : List (Var n)) → has-all ms (triple a b c) ≡ false → On t (triple-solved t a b c v) ms
  triple-elsewhere ms h = on λ ps w x y i j →
    changed (λ d → cut t ps d ≡ cut t ps (look t x y)) _ t b c x y refl
      (λ { refl refl → cong (λ p → cell (low (look t b c)) (high (look t b c)) (renamed p v (inside t ps (thirds (look t b c)))))
                            (no-place ms ps a w (third-missing (is-in ms a) (is-in ms b) (is-in ms c) h i j)) })

  triple-still : Still t (triple-solved t a b c v)
  triple-still x y e = changed (λ d → is-zero (high d) ≡ true) _ t b c x y e (λ _ _ → e)

-- Under several orders
Elsewhere : List (Var n) → List (Order n) → Set
Elsewhere ms []                 = ⊤
Elsewhere ms ((a , b , c) ∷ os) = (choose (is-in ms a) (choose (is-in ms b) (is-in ms c) false) false ≡ false) × Elsewhere ms os

store-elsewhere : (t : Ledger n) (v : Nat) (os : List (Order n)) (ms : List (Var n)) → Elsewhere ms os → On t (store t v os) ms
store-elsewhere t v []                 ms _       = on-same t ms
store-elsewhere t v ((a , b , c) ∷ os) ms (h , hs) = on-then (triple-elsewhere t a b c v ms h) (store-elsewhere (triple-solved t a b c v) v os ms hs)

store-still : (t : Ledger n) (v : Nat) (os : List (Order n)) → Still t (store t v os)
store-still t v []                 x y e = e
store-still t v ((a , b , c) ∷ os) x y e = store-still (triple-solved t a b c v) v os x y (triple-still t a b c v x y e)

all-orders-elsewhere : (ms : List (Var n)) (a b c : Var n) → choose (is-in ms a) (choose (is-in ms b) (is-in ms c) false) false ≡ false → Elsewhere ms ((a , b , c) ∷ other-orders a b c)
all-orders-elsewhere ms a b c = by (is-in ms a) (is-in ms b) (is-in ms c)
  where
  All : Bool → Bool → Bool → Set
  All p q r = choose p (choose q r false) false ≡ false
  by : (p q r : Bool) → All p q r → All p q r × (All p r q × (All q p r × (All q r p × (All r p q × (All r q p × ⊤)))))
  by true  true  true  ()
  by true  true  false _ = refl , refl , refl , refl , refl , refl , tt
  by true  false true  _ = refl , refl , refl , refl , refl , refl , tt
  by true  false false _ = refl , refl , refl , refl , refl , refl , tt
  by false true  true  _ = refl , refl , refl , refl , refl , refl , tt
  by false true  false _ = refl , refl , refl , refl , refl , refl , tt
  by false false true  _ = refl , refl , refl , refl , refl , refl , tt
  by false false false _ = refl , refl , refl , refl , refl , refl , tt

------------------------------------------------------------------------
-- 4. What is read of these members is the same.

Under : List (Var n) → List (Var n) → Set
Under ms []       = ⊤
Under ms (g ∷ gs) = (is-in ms g ≡ true) × Under ms gs

All-under : List (Var n) → List (List (Var n)) → Set
All-under ms []       = ⊤
All-under ms (g ∷ gs) = Under ms g × All-under ms gs

private
  same-self : (a : Var n) → same a a ≡ true
  same-self {suc n} (inl _) = refl
  same-self {suc n} (inr a) = same-self a

  one-more : (ms : List (Var n)) (m : Var n) (gs : List (Var n)) → Under ms gs → Under (m ∷ ms) gs
  one-more ms m []       _       = tt
  one-more ms m (g ∷ gs) (h , H) = by (same g m) , one-more ms m gs H
    where
    by : (d : Bool) → choose d true (is-in ms g) ≡ true
    by true  = refl
    by false = h

under-self : (ms : List (Var n)) → Under ms ms
under-self []       = tt
under-self (m ∷ ms) = cong (λ d → choose d true (is-in ms m)) (same-self m) , one-more ms m ms (under-self ms)

each-same : {f g : X → Y} (F : Family X n) → ((i : Var n) → f (at F i) ≡ g (at F i)) → each f F ≡ each g F
each-same {n = zero}  _       h = refl
each-same {n = suc n} (F , x) h = cong₂ _,_ (each-same F (λ i → h (inr i))) (h (inl tt))

module _ {t u : Ledger n} {ms : List (Var n)} (o : On t u ms) where

  apart-same : (x y : Var n) → is-in ms x ≡ true → is-in ms y ≡ true → apart u x y ≡ apart t x y
  apart-same x y i j = cong (λ c → is-zero (high c)) (same-cut o {zero} tt (λ ()) x y i j)

  from-same : (i : Var n) (g : List (Var n)) → is-in ms i ≡ true → Under ms g → from-all u i g ≡ from-all t i g
  from-same i []       h _       = refl
  from-same i (m ∷ g) h (k , K) = cong₂ (λ p q → choose p q false) (apart-same m i k h) (from-same i g h K)

  private
    under-both : (g h : List (Var n)) → Under ms g → Under ms h → Under ms (g ++ h)
    under-both []       h _       H = H
    under-both (m ∷ g) h (k , K) H = k , under-both g h K H

    beside-under : (g : List (Var n)) (b : Bool) (r : Grown n) → Under ms g → All-under ms (with-own r) → All-under ms (with-own (beside g b r))
    beside-under g true  (grown h hs) G (H , Hs) = H , G , Hs
    beside-under g false (grown h hs) G (H , Hs) = under-both h g H G , Hs

    grow-under : (i : Var n) (gs : List (List (Var n))) → is-in ms i ≡ true → All-under ms gs → All-under ms (with-own (grow t i gs))
    grow-under i []       h _        = (h , tt) , tt
    grow-under i (g ∷ gs) h (G , Gs) = beside-under g (from-all t i g) (grow t i gs) G (grow-under i gs h Gs)

    grow-same : (i : Var n) (gs : List (List (Var n))) → is-in ms i ≡ true → All-under ms gs → grow u i gs ≡ grow t i gs
    grow-same i []       h _        = refl
    grow-same i (g ∷ gs) h (G , Gs) = cong₂ (beside g) (from-same i g h G) (grow-same i gs h Gs)

  regions-under : (ks : List (Var n)) → Under ms ks → All-under ms (regions-of t ks)
  regions-under []       _       = tt
  regions-under (k ∷ ks) (h , H) = grow-under k (regions-of t ks) h (regions-under ks H)

  regions-same : (ks : List (Var n)) → Under ms ks → regions-of u ks ≡ regions-of t ks
  regions-same []       _       = refl
  regions-same (k ∷ ks) (h , H) = trans (cong (λ gs → with-own (grow u k gs)) (regions-same ks H)) (cong with-own (grow-same k (regions-of t ks) h (regions-under ks H)))

  part-same : (ps : Family (Var n) m) → Within ms ps → part u ps ≡ part t ps
  part-same ps h = each-same ps λ i → each-same ps λ j → trans (cut-free u t ps (look u (at ps i) (at ps j))) (same-cut o ps h (at ps i) (at ps j) (h i) (h j))

  private
    within : (g : List (Var n)) → Under ms g → Within ms (as-family g)
    within (m ∷ g) (h , H) (inl _) = h
    within (m ∷ g) (h , H) (inr i) = within g H i

  module _ (which : {m : Nat} → Choice m) (ns : Family Nat n) where

    all-same : (gs : List (List (Var n))) → All-under ms gs → all-in which ns u gs ≡ all-in which ns t gs
    all-same []       _        = refl
    all-same (g ∷ gs) (G , Gs) = cong₂ plus (cong (limits-at which (each (at ns) (as-family g))) (part-same (as-family g) (within g G))) (all-same gs Gs)

    tally-same : tally which ns u ms ≡ tally which ns t ms
    tally-same = trans (cong (λ gs → size gs , all-in which ns u gs) (regions-same ms (under-self ms)))
                       (cong (size (regions-of t ms) ,_) (all-same (regions-of t ms) (regions-under ms (under-self ms))))
