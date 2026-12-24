{-# OPTIONS --safe --cubical-compatible #-}

-- Chains of different identifiers have one ordered outcome at every fuel. So the
-- families may be compared: what differs in their time isn't due to their answers.
module CA10C.Fresh where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Lift using (length)
open import CA10C.Chains

-- Each identifier is new when it is met.
Fresh : Decisions → List ID → Set
Fresh δ []       = ⊤
Fresh δ (i ∷ is) = (decided i δ ≡ nothing) × Fresh ((i , true) ∷ δ) is

same-outcome : (f : Nat) (δ : Decisions) (is : List ID) → Fresh δ is
             → search f δ (chain is) ≡ countdown f (length is)
same-outcome f       δ []       _       = refl
same-outcome zero    δ (i ∷ is) (new , _) rewrite new = refl
same-outcome (suc f) δ (i ∷ is) (new , more) rewrite new =
  cong (join (outcome (suc (length is) ∷ []) exhausted)) (same-outcome f ((i , true) ∷ δ) is more)

unlooked-outcome : (f : Nat) (is : List ID) → unlooked f (chain is) ≡ countdown f (length is)
unlooked-outcome f       []       = refl
unlooked-outcome zero    (i ∷ is) = refl
unlooked-outcome (suc f) (i ∷ is) = cong (join (outcome (suc (length is) ∷ []) exhausted)) (unlooked-outcome f is)

------------------------------------------------------------------------
-- Identifiers of different lengths are different, so a family needs no more than
-- the lengths of its words.

<-irreflexive : (n : Nat) → suc n ≤ n → ⊥
<-irreflexive (suc n) p = <-irreflexive n p

same-length : (i j : ID) → sameID i j ≡ true → length i ≡ length j
same-length []          []          _ = refl
same-length (false ∷ i) (false ∷ j) e = cong suc (same-length i j e)
same-length (true ∷ i)  (true ∷ j)  e = cong suc (same-length i j e)

shorter-differs : (i j : ID) → suc (length j) ≤ length i → sameID i j ≡ false
shorter-differs i j p with sameID i j | same-length i j
... | false | _ = refl
... | true  | e = ⊥-elim (absurd (length i) (e refl) p)
  where
  absurd : (a : Nat) → a ≡ length j → suc (length j) ≤ a → ⊥
  absurd _ refl = <-irreflexive (length j)

-- All identifiers of the store are shorter than `m`.
Below : Nat → Decisions → Set
Below m []            = ⊤
Below m ((j , _) ∷ δ) = (suc (length j) ≤ m) × Below m δ

weaker : (m n : Nat) (δ : Decisions) → m ≤ n → Below m δ → Below n δ
weaker m n []            p _       = tt
weaker m n ((j , _) ∷ δ) p (q , r) = ≤-trans (suc (length j)) m n q p , weaker m n δ p r
  where
  ≤-trans : (a b c : Nat) → a ≤ b → b ≤ c → a ≤ c
  ≤-trans zero    b       c       _ _ = tt
  ≤-trans (suc a) (suc b) (suc c) p q = ≤-trans a b c p q

below-new : (i : ID) (δ : Decisions) → Below (length i) δ → decided i δ ≡ nothing
below-new i []            _       = refl
below-new i ((j , _) ∷ δ) (p , q) rewrite shorter-differs i j p = below-new i δ q

module Family (w : Nat → ID) (length-w : (d : Nat) → length (w d) ≡ odd d) where

  fresh-from : (d n : Nat) (δ : Decisions) → Below (odd d) δ → Fresh δ (along w d n)
  fresh-from d zero    δ b = tt
  fresh-from d (suc n) δ b =
    below-new (w d) δ (at (length-w d)) ,
    fresh-from (suc d) n ((w d , true) ∷ δ) (longer (length-w d) , weaker (odd d) (odd (suc d)) δ up b)
    where
    at : length (w d) ≡ odd d → Below (length (w d)) δ
    at e rewrite e = b
    up : odd d ≤ suc (suc (odd d))
    up = ≤-suc (odd d) (suc (odd d)) (≤-suc (odd d) (odd d) (≤-refl (odd d)))
    longer : length (w d) ≡ odd d → suc (length (w d)) ≤ suc (suc (odd d))
    longer e rewrite e = ≤-suc (odd d) (odd d) (≤-refl (odd d))

  length-along : (d n : Nat) → length (along w d n) ≡ n
  length-along d zero    = refl
  length-along d (suc n) = cong suc (length-along (suc d) n)

  outcome-of : (f n : Nat) → search f [] (chain (along w 0 n)) ≡ countdown f n
  outcome-of f n = trans (same-outcome f [] (along w 0 n) (fresh-from 0 n [] tt)) (cong (countdown f) (length-along 0 n))

length-prefix : (d : Nat) → length (prefix d) ≡ odd d
length-prefix zero    = refl
length-prefix (suc d) = cong (λ l → suc (suc l)) (length-prefix d)

length-half : (d : Nat) → length (half d) ≡ odd d
length-half d = trans (front d d) (twice d)
  where
  length-zeros : (d : Nat) → length (zeros d) ≡ d
  length-zeros zero    = refl
  length-zeros (suc d) = cong suc (length-zeros d)
  -- `k` zeros in front and `e` behind.
  sum : Nat → Nat → Nat
  sum zero    e = suc e
  sum (suc k) e = suc (sum k e)
  front : (k e : Nat) → length (before k (true ∷ zeros e)) ≡ sum k e
  front zero    e = cong suc (length-zeros e)
  front (suc k) e = cong suc (front k e)
  shift : (k e : Nat) → sum k (suc e) ≡ suc (sum k e)
  shift zero    e = refl
  shift (suc k) e = cong suc (shift k e)
  twice : (d : Nat) → sum d d ≡ odd d
  twice zero    = refl
  twice (suc d) = cong suc (trans (shift d d) (cong suc (twice d)))

length-scattered : (d : Nat) → length (scattered d) ≡ odd d
length-scattered d = full (odd d) d
  where
  full : (l n : Nat) → length (digits l n) ≡ l
  full zero    n = refl
  full (suc l) n = cong suc (full l (fst (halve n)))

length-word : (p : Steps) (d : Nat) → length (word p d) ≡ odd d
length-word p zero    = refl
length-word p (suc d) = cong (λ l → suc (suc l)) (length-word p d)

nested-along : (p : Steps) (d n : Nat) → nested p d (word p d) n ≡ along (word p) d n
nested-along p d zero    = refl
nested-along p d (suc n) =
  cong (word p d ∷_) (trans (nested-step (p d) p (suc d) (word p d) n) (nested-along p (suc d) n))

-- Whatever the bits are.
nested-outcome : (p : Steps) (f n : Nat) → search f [] (chain (nested p 0 (false ∷ []) n)) ≡ countdown f n
nested-outcome p f n = trans (cong (λ is → search f [] (chain is)) (nested-along p 0 n)) (Family.outcome-of (word p) (length-word p) f n)

module Prefix    = Family prefix length-prefix
module Half      = Family half length-half
module Scattered = Family scattered length-scattered
