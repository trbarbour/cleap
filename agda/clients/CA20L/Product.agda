{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20L, the search of a pair whose two trees have no key in common. The second tree is
-- gone through once, before the first answer of the first tree is served, and not at all if
-- there is none. Every first answer selects by the fuel that IT has left. Of the caller's
-- decisions nothing is asked: the record is made after them, and they don't change on the way.
module CA20L.Product where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst ; ∈-++⁺)
open import Kics.Runtime
open import Kics.Supplies using (_occurs-in_)
open import Link.States using (sameID-true)
open import CA13I.Keys using (keys ; Agree ; agree-refl ; agree-left ; agree-right ; agree-++ ; known ; merge)
open import CA13I.Replay using (Trace ; trace ; traced)
open import CA20L.Priced

private variable
  A B C X : Set

pair : Tree A → Tree B → Tree (A × B)
pair t u = t >>=ᵀ λ a → u >>=ᵀ λ b → ret (a , b)

-- No split of `t` is on a key of `u`.
Separate : Tree A → Tree B → Set
Separate t u = (i : ID) → i occurs-in t → i occurs-in u → ⊥

------------------------------------------------------------------------
-- The product. `f` is what is kept of an answer of the second tree, and `use` puts it together
-- with a first answer, the decisions of that one and the fuel that is left after both.

product : (f : Decisions → B → X) (use : Decisions → A → Nat → X → C) → Nat → Decisions → Tree A → Tree B → Outcome C
product f use n δ t u = shareᴸ (gather f n 0 [] δ u) λ r → walk (λ m own a → select (use own a) m r) n [] δ t

private
  no-longer : (i j : ID) (b : Bool) (δ : Decisions) → (i ≡ j → ⊥) → decided i δ ≡ decided i ((j , b) ∷ δ)
  no-longer i j b δ ne with sameID i j in e
  ... | true  = ⊥-elim (ne (sameID-true i j e))
  ... | false = refl

  -- A decision on a key that isn't in the tree changes nothing there.
  unseen : (u : Tree B) (j : ID) (b : Bool) {δ ε : Decisions} → (j occurs-in u → ⊥) → Agree (keys u) δ ε → Agree (keys u) δ ((j , b) ∷ ε)
  unseen (ret _)        j b no a       = tt
  unseen (choice i l r) j b {δ} {ε} no (e , a) = trans e (no-longer i j b ε (λ q → no (inl (sym q)))) ,
    agree-++ (keys l) (keys r) (unseen l j b (λ o → no (inr (inl o))) (agree-left (keys l) (keys r) a)) (unseen r j b (λ o → no (inr (inr o))) (agree-right (keys l) (keys r) a))
  unseen fail           j b no a       = tt

  walk-pair  : (h : Worker (A × B) C) (n : Nat) (own δ : Decisions) (r : Worker A C) (t : Tree A) (u : Tree B) (n₀ : Nat) (δ₀ : Decisions)
             → ((m : Nat) (own ε : Decisions) (a : A) → m ≤ n₀ → Agree (keys u) δ₀ ε → r m own a ≡ walk (λ k o b → h k o (a , b)) m own ε u)
             → n ≤ n₀ → Separate t u → Agree (keys u) δ₀ δ → walk r n own δ t ≡ walk h n own δ (pair t u)
  walk-pairC : (d : Maybe Bool) (h : Worker (A × B) C) (n : Nat) (own δ : Decisions) (r : Worker A C) (i : ID) (t t′ : Tree A) (u : Tree B) (n₀ : Nat) (δ₀ : Decisions)
             → ((m : Nat) (own ε : Decisions) (a : A) → m ≤ n₀ → Agree (keys u) δ₀ ε → r m own a ≡ walk (λ k o b → h k o (a , b)) m own ε u)
             → n ≤ n₀ → Separate (choice i t t′) u → Agree (keys u) δ₀ δ → walkC r d n own δ i t t′ ≡ walkC h d n own δ i (pair t u) (pair t′ u)

  -- An answer that is put into a pair at the end, or by the worker
  walk-ret  : (g : A → B) (h : Worker B C) (n : Nat) (own δ : Decisions) (t : Tree A) → walk (λ k o a → h k o (g a)) n own δ t ≡ walk h n own δ (t >>=ᵀ λ a → ret (g a))
  walk-retC : (d : Maybe Bool) (g : A → B) (h : Worker B C) (n : Nat) (own δ : Decisions) (i : ID) (l r : Tree A)
            → walkC (λ k o a → h k o (g a)) d n own δ i l r ≡ walkC h d n own δ i (l >>=ᵀ λ a → ret (g a)) (r >>=ᵀ λ a → ret (g a))
  walk-ret g h n own δ (ret a)        = refl
  walk-ret g h n own δ (choice i l r) = walk-retC (decided i δ) g h n own δ i l r
  walk-ret g h n own δ fail           = refl
  walk-retC (just false) g h n       own δ i l r = walk-ret g h n own δ l
  walk-retC (just true)  g h n       own δ i l r = walk-ret g h n own δ r
  walk-retC nothing      g h zero    own δ i l r = refl
  walk-retC nothing      g h (suc n) own δ i l r = joined (walk-ret g h n _ _ l) (walk-ret g h n _ _ r)

  walk-pair h n own δ r (ret a)         u n₀ δ₀ same p s a₀ = trans (same n own δ a p a₀) (walk-ret (a ,_) h n own δ u)
  walk-pair h n own δ r (choice i t t′) u n₀ δ₀ same p s a₀ = walk-pairC (decided i δ) h n own δ r i t t′ u n₀ δ₀ same p s a₀
  walk-pair h n own δ r fail            u n₀ δ₀ same p s a₀ = refl
  walk-pairC (just false) h n       own δ r i t t′ u n₀ δ₀ same p s a₀ = walk-pair h n own δ r t u n₀ δ₀ same p (λ j o → s j (inr (inl o))) a₀
  walk-pairC (just true)  h n       own δ r i t t′ u n₀ δ₀ same p s a₀ = walk-pair h n own δ r t′ u n₀ δ₀ same p (λ j o → s j (inr (inr o))) a₀
  walk-pairC nothing      h zero    own δ r i t t′ u n₀ δ₀ same p s a₀ = refl
  walk-pairC nothing      h (suc n) own δ r i t t′ u n₀ δ₀ same p s a₀ = joined
    (walk-pair h n _ _ r t u n₀ δ₀ same less (λ j o → s j (inr (inl o))) (unseen u i false (s i (inl refl)) a₀))
    (walk-pair h n _ _ r t′ u n₀ δ₀ same less (λ j o → s j (inr (inr o))) (unseen u i true (s i (inl refl)) a₀))
    where
    lower : (n m : Nat) → suc n ≤ m → n ≤ m
    lower zero    m       p = tt
    lower (suc n) (suc m) p = lower n m p
    less = lower n n₀ p

------------------------------------------------------------------------
-- The theorem, for any observer `h` of the pair that can be computed from what was kept: for all
-- fuel and all decisions of the caller

product-right : (f : Decisions → B → X) (use : Decisions → A → Nat → X → C) (h : Worker (A × B) C)
              → ((m : Nat) (own₁ own₂ : Decisions) (a : A) (b : B) → h m (own₂ ++ own₁) (a , b) ≡ one (use own₁ a m (f own₂ b)))
              → (t : Tree A) (u : Tree B) → Separate t u → (n : Nat) (δ : Decisions) → product f use n δ t u ≡ walk h n [] δ (pair t u)
product-right f use h fits t u s n δ = walk-pair h n [] δ (λ m own a → select (use own a) m (gather f n 0 [] δ u)) t u n δ
  (λ m own ε a p e → select-right f (use own a) (λ k o b → h k o (a , b)) own (λ k o b → fits k own o a b) u m n δ ε p e)
  (≤-refl n) s (agree-refl (keys u) δ)

-- The answers, their order and number, and the cut, as the search has them
pairs : Nat → Decisions → Tree A → Tree B → Outcome (A × B)
pairs = product (λ _ b → b) (λ _ a _ b → a , b)

pairs-right : (t : Tree A) (u : Tree B) → Separate t u → (n : Nat) (δ : Decisions) → pairs n δ t u ≡ search n δ (pair t u)
pairs-right t u s n δ = trans (product-right (λ _ b → b) (λ _ a _ b → a , b) values (λ _ _ _ _ _ → refl) t u s n δ) (walk-search n [] δ (pair t u))

-- And with the decisions of each pair and the fuel it has left, for a client that goes on
pair-traces : Nat → Decisions → Tree A → Tree B → Outcome (Trace (A × B))
pair-traces = product (λ own b → own , b) (λ own₁ a m x → trace (a , snd x) (fst x ++ own₁) m)

traces-right : (t : Tree A) (u : Tree B) → Separate t u → (n : Nat) (δ : Decisions) → pair-traces n δ t u ≡ traced n δ (pair t u)
traces-right t u s n δ = trans (product-right (λ own b → own , b) (λ own₁ a m x → trace (a , snd x) (fst x ++ own₁) m) traces (λ _ _ _ _ _ → refl) t u s n δ) (walk-traced n δ (pair t u))

------------------------------------------------------------------------
-- A test for two trees that nothing is known of. Every key of the one is looked for in the other.

known-key : (i : ID) (ks : List ID) → i ∈ ks → known i ks ≡ true
known-key i (k ∷ ks) (inl refl) = cong (λ c → c || known i ks) (self i)
  where
  self : (i : ID) → sameID i i ≡ true
  self []          = refl
  self (false ∷ i) = self i
  self (true ∷ i)  = self i
known-key i (k ∷ ks) (inr m)    = with-true (sameID i k) (known-key i ks m)
  where
  with-true : (c : Bool) {d : Bool} → d ≡ true → (c || d) ≡ true
  with-true true  e = refl
  with-true false e = e

none-known : List ID → List ID → Bool
none-known []       js = true
none-known (i ∷ is) js = by (known i js)
  module None-known where
  by : Bool → Bool
  by true  = false
  by false = none-known is js

separate : Tree A → Tree B → Bool
separate t u = none-known (keys t) (keys u)

private
  key-of : (t : Tree A) (i : ID) → i occurs-in t → i ∈ keys t
  key-of (choice j l r) i (inl e)       = inl (sym e)
  key-of (choice j l r) i (inr (inl o)) = inr (∈-++⁺ (keys l) (inl (key-of l i o)))
  key-of (choice j l r) i (inr (inr o)) = inr (∈-++⁺ (keys l) (inr (key-of r i o)))

  not-both : {c : Bool} → c ≡ true → c ≡ false → ⊥
  not-both refl ()

  none : (is js : List ID) → none-known is js ≡ true → (i : ID) → i ∈ is → i ∈ js → ⊥
  none []       js e i () n
  none (k ∷ is) js e i m n = go (known k js) refl e m
    where
    go : (c : Bool) → known k js ≡ c → None-known.by k is js c ≡ true → i ∈ (k ∷ is) → ⊥
    go true  q e m = not-both e refl
    go false q e (inl p) = not-both (known-key k js (subst (_∈ js) (sym p) n)) q
    go false q e (inr m) = none is js e i m n

separate-sound : (t : Tree A) (u : Tree B) → separate t u ≡ true → Separate t u
separate-sound t u e i o o′ = none (keys t) (keys u) e i (key-of t i o) (key-of u i o′)

-- So this is right for all pairs of trees, without a premise.
checked : Nat → Decisions → Tree A → Tree B → Outcome (A × B)
checked n δ t u = by (separate t u)
  module Checked where
  by : Bool → Outcome _
  by true  = pairs n δ t u
  by false = search n δ (pair t u)

checked-right : (t : Tree A) (u : Tree B) (n : Nat) (δ : Decisions) → checked n δ t u ≡ search n δ (pair t u)
checked-right t u n δ = go (separate t u) refl
  where
  go : (c : Bool) → separate t u ≡ c → Checked.by n δ t u c ≡ search n δ (pair t u)
  go true  e = pairs-right t u (separate-sound t u e) n δ
  go false e = refl
