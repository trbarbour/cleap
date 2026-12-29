{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33D, the theorem about numbers. For any family of members that each show finitely many things:
--
--   the union and all pairs together  ≤  all single members and all triples together,
--
-- and the two sides are equal just when nothing is shown by four different members. Nothing is
-- subtracted in it. The members are added one after the other. What the new one has in common with
-- the earlier ones is a family of its own, and for that one CA29D's theorem says all: its pairs
-- are the triples with the new member.

module CA33D.Fourth where

open import Kics.Base
open import Kics.Bag using (Discrete ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (# ; _⊕_ ; arrange ; +-mono ; +-comm ; reflexive ; ≤-cancel ; +-cancel)
open import CA13H.Language using (Var ; _⇔_)
open import CA15C.Finite using (size ; inl≢inr ; inr-same)
open import CA28P.Lists using (Listing)
open import CA29D.Exact using (listing-as) renaming (module General to Pairs)
open import CA29D.Forest using (Family ; at ; module Sums)

private variable
  n : Nat

-- Of four things, two are the same.
Repeated : {A : Set} → A → A → A → A → Set
Repeated i j k l = (i ≡ j) ⊎ ((i ≡ k) ⊎ ((i ≡ l) ⊎ ((j ≡ k) ⊎ ((j ≡ l) ⊎ (k ≡ l)))))

module AllTriples {X : Set} (meet : X → X → X) (number : X → Nat) where
  open Sums meet number using (pairs ; met-with)

  triples : Family X n → Nat
  triples {zero}  _        = 0
  triples {suc n} (xs , x) = triples xs + pairs (met-with xs x)

module General {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
               (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
               (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Sums meet number using (singles ; pairs ; with-each ; met-with)
  open AllTriples meet number public
  open Pairs d Shows listed meet meet-exact number number-right using (Some ; union ; shared ; one-step ; no-members ; lower ; lower-reached ; lower-rare ; Rare ; Two ; rare-two ; two-rare)

  ----------------------------------------------------------------------
  -- 1. What a member has in common with each of a family, as a family

  at-met : (xs : Family X n) (x : X) (i : Var n) → at (met-with xs x) i ≡ meet (at xs i) x
  at-met {suc n} (xs , y) x (inl _) = refl
  at-met {suc n} (xs , y) x (inr i) = at-met xs x i

  singles-met : (xs : Family X n) (x : X) → singles (met-with xs x) ≡ with-each xs x
  singles-met {zero}  _        x = refl
  singles-met {suc n} (xs , y) x = cong (_+ number (meet y x)) (singles-met xs x)

  some-met : (xs : Family X n) (x : X) (a : A) → (Some xs a × Shows x a) ⇔ Some (met-with xs x) a
  some-met {zero}  _        x a = (λ { (() , _) }) , λ ()
  some-met {suc n} (xs , y) x a = (λ { (inl s , p) → inl (fst (some-met xs x a) (s , p)) ; (inr q , p) → inr (snd (meet-exact y x a) (q , p)) })
    , λ { (inl s) → let t , p = snd (some-met xs x a) s in inl t , p ; (inr m) → let q , p = fst (meet-exact y x a) m in inr q , p }

  private
    K : (xs : Family X n) (x : X) → Nat
    K xs x = size (fst (shared xs x))

    is-union : (xs : Family X n) (x : X) → Listing d (Some (met-with xs x)) (fst (shared xs x))
    is-union xs x = listing-as d (fst (shared xs x)) (some-met xs x) (snd (shared xs x))

    -- Both sides for one member more, with what it shares on each side
    left-side : (u v k p w x : Nat) → u + k ≡ v + x → (u + (p + w)) + k ≡ ((v + p) + w) + x
    left-side u v k p w x e = trans (arrange (u ∷ p ∷ w ∷ k ∷ []) ((# 0 ⊕ (# 1 ⊕ # 2)) ⊕ # 3) ((# 0 ⊕ # 3) ⊕ (# 1 ⊕ # 2)) refl)
      (trans (cong (_+ (p + w)) e) (arrange (v ∷ x ∷ p ∷ w ∷ []) ((# 0 ⊕ # 1) ⊕ (# 2 ⊕ # 3)) (((# 0 ⊕ # 2) ⊕ # 3) ⊕ # 1) refl))

    right-side : (s x t t′ k : Nat) → ((s + x) + (t + t′)) + k ≡ ((s + t) + (k + t′)) + x
    right-side s x t t′ k = arrange (s ∷ x ∷ t ∷ t′ ∷ k ∷ []) (((# 0 ⊕ # 1) ⊕ (# 2 ⊕ # 3)) ⊕ # 4) (((# 0 ⊕ # 2) ⊕ (# 4 ⊕ # 3)) ⊕ # 1) refl

    drop : (k a b : Nat) → a + k ≤ b + k → a ≤ b
    drop k a b l = ≤-cancel k a b (subst (_≤ k + b) (+-comm a k) (subst (a + k ≤_) (+-comm b k) l))

    drop≡ : (k : Nat) {a b : Nat} → a + k ≡ b + k → a ≡ b
    drop≡ k {a} {b} e = +-cancel k (trans (+-comm k a) (trans e (+-comm b k)))

    both : {a b c e : Nat} → a ≡ b → c ≡ e → a + c ≡ b + e
    both refl refl = refl

    both-ways : (a b : Nat) → a ≤ b → b ≤ a → a ≡ b
    both-ways zero    zero    _ _ = refl
    both-ways zero    (suc b) _ ()
    both-ways (suc a) zero    () _
    both-ways (suc a) (suc b) p q = cong suc (both-ways a b p q)

    -- If two sums are the same, and no part is above its counterpart, the parts are the same.
    each-tight : (a b c e : Nat) → a ≤ b → c ≤ e → a + c ≡ b + e → (a ≡ b) × (c ≡ e)
    each-tight a b c e p q s = first , +-cancel b (trans (cong (_+ c) (sym first)) s)
      where
      first : a ≡ b
      first = both-ways a b p (drop e b a (subst (_≤ a + e) s (+-mono a a c e (≤-refl a) q)))

    -- The pairs of what the new member shares
    within : (xs : Family X n) (x : X) → with-each xs x ≤ K xs x + pairs (met-with xs x)
    within xs x = subst (_≤ K xs x + pairs (met-with xs x)) (singles-met xs x) (lower (met-with xs x) (fst (shared xs x)) (is-union xs x))

  ----------------------------------------------------------------------
  -- 2. The inequality

  never-above : (xs : Family X n) (us : List A) → Listing d (Some xs) us → size us + pairs xs ≤ singles xs + triples xs
  never-above {zero}  _        us U = reflexive (trans (cong (_+ 0) (no-members us U)) refl)
  never-above {suc n} (xs , x) us U = drop (K xs x) (size us + (pairs xs + W)) ((singles xs + number x) + (triples xs + T))
    (subst (_≤ ((singles xs + number x) + (triples xs + T)) + K xs x) (sym (left-side (size us) (size V) (K xs x) (pairs xs) W (number x) (one-step xs x us U)))
      (subst (((size V + pairs xs) + W) + number x ≤_) (sym (right-side (singles xs) (number x) (triples xs) T (K xs x)))
        (+-mono ((size V + pairs xs) + W) ((singles xs + triples xs) + (K xs x + T)) (number x) (number x)
          (+-mono (size V + pairs xs) (singles xs + triples xs) W (K xs x + T) (never-above xs V (snd (union xs))) (within xs x)) (≤-refl (number x)))))
    where
    V = fst (union xs)
    W = with-each xs x
    T = pairs (met-with xs x)

  ----------------------------------------------------------------------
  -- 3. When it is an equation: the new member shares nothing with three earlier ones together

  Thin : Family X n → A → Set
  Thin {zero}  _        a = ⊤
  Thin {suc n} (xs , x) a = Thin xs a × Rare (met-with xs x) a

  thin-exact : (xs : Family X n) (us : List A) → Listing d (Some xs) us → ((a : A) → Thin xs a) → size us + pairs xs ≡ singles xs + triples xs
  thin-exact {zero}  _        us U h = cong (_+ 0) (no-members us U)
  thin-exact {suc n} (xs , x) us U h = drop≡ (K xs x)
    (trans (left-side (size us) (size (fst (union xs))) (K xs x) (pairs xs) (with-each xs x) (number x) (one-step xs x us U))
      (trans (cong (_+ number x) (both (thin-exact xs (fst (union xs)) (snd (union xs)) (λ a → fst (h a)))
                                      (trans (sym (singles-met xs x)) (lower-reached (met-with xs x) (fst (shared xs x)) (is-union xs x) (λ a → snd (h a))))))
        (sym (right-side (singles xs) (number x) (triples xs) (pairs (met-with xs x)) (K xs x)))))

  exact-thin : (xs : Family X n) (us : List A) → Listing d (Some xs) us → size us + pairs xs ≡ singles xs + triples xs → (a : A) → Thin xs a
  exact-thin {zero}  _        us U e a = tt
  exact-thin {suc n} (xs , x) us U e a = exact-thin xs V (snd (union xs)) (fst tight) a
    , lower-rare (met-with xs x) (fst (shared xs x)) (is-union xs x) (trans (singles-met xs x) (snd tight)) a
    where
    V = fst (union xs)
    W = with-each xs x
    T = pairs (met-with xs x)
    tight = each-tight (size V + pairs xs) (singles xs + triples xs) W (K xs x + T) (never-above xs V (snd (union xs))) (within xs x)
      (drop≡ (number x) (trans (sym (left-side (size us) (size V) (K xs x) (pairs xs) W (number x) (one-step xs x us U)))
        (trans (cong (_+ K xs x) e) (right-side (singles xs) (number x) (triples xs) T (K xs x)))))

  ----------------------------------------------------------------------
  -- 4. The same in terms of the members, whatever their order

  -- Of any four members that show `a`, two are the same one.
  Three : Family X n → A → Set
  Three {n} xs a = (i j k l : Var n) → Shows (at xs i) a → Shows (at xs j) a → Shows (at xs k) a → Shows (at xs l) a → Repeated i j k l

  private
    into-met : (xs : Family X n) (x : X) (i : Var n) (a : A) → Shows (at xs i) a → Shows x a → Shows (at (met-with xs x) i) a
    into-met xs x i a p q = subst (λ y → Shows y a) (sym (at-met xs x i)) (snd (meet-exact (at xs i) x a) (p , q))

    out-of-met : (xs : Family X n) (x : X) (i : Var n) (a : A) → Shows (at (met-with xs x) i) a → Shows (at xs i) a × Shows x a
    out-of-met xs x i a p = fst (meet-exact (at xs i) x a) (subst (λ y → Shows y a) (at-met xs x i) p)

  thin-three : (xs : Family X n) (a : A) → Thin xs a → Three xs a
  thin-three {suc n} (xs , x) a (h , r) = go
    where
    -- Three earlier members that the new one meets
    of-three : (i j k : Var n) → Shows (at xs i) a → Shows (at xs j) a → Shows (at xs k) a → Shows x a → (i ≡ j) ⊎ ((j ≡ k) ⊎ (i ≡ k))
    of-three i j k p q s t = rare-two (met-with xs x) a r i j k (into-met xs x i a p t) (into-met xs x j a q t) (into-met xs x k a s t)
    go : Three {suc n} (xs , x) a
    go (inl _) (inl _) _       _       _ _ _ _ = inl refl
    go (inl _) (inr _) (inl _) _       _ _ _ _ = inr (inl refl)
    go (inl _) (inr _) (inr _) (inl _) _ _ _ _ = inr (inr (inl refl))
    go (inl _) (inr j) (inr k) (inr l) p q s t = by (of-three j k l q s t p)
      where
      by : _ → Repeated (inl tt) (inr j) (inr k) (inr l)
      by (inl e)       = inr (inr (inr (inl (cong inr e))))
      by (inr (inl e)) = inr (inr (inr (inr (inr (cong inr e)))))
      by (inr (inr e)) = inr (inr (inr (inr (inl (cong inr e)))))
    go (inr _) (inl _) (inl _) _       _ _ _ _ = inr (inr (inr (inl refl)))
    go (inr _) (inl _) (inr _) (inl _) _ _ _ _ = inr (inr (inr (inr (inl refl))))
    go (inr i) (inl _) (inr k) (inr l) p q s t = by (of-three i k l p s t q)
      where
      by : _ → Repeated (inr i) (inl tt) (inr k) (inr l)
      by (inl e)       = inr (inl (cong inr e))
      by (inr (inl e)) = inr (inr (inr (inr (inr (cong inr e)))))
      by (inr (inr e)) = inr (inr (inl (cong inr e)))
    go (inr _) (inr _) (inl _) (inl _) _ _ _ _ = inr (inr (inr (inr (inr refl))))
    go (inr i) (inr j) (inl _) (inr l) p q s t = by (of-three i j l p q t s)
      where
      by : _ → Repeated (inr i) (inr j) (inl tt) (inr l)
      by (inl e)       = inl (cong inr e)
      by (inr (inl e)) = inr (inr (inr (inr (inl (cong inr e)))))
      by (inr (inr e)) = inr (inr (inl (cong inr e)))
    go (inr i) (inr j) (inr k) (inl _) p q s t = by (of-three i j k p q s t)
      where
      by : _ → Repeated (inr i) (inr j) (inr k) (inl tt)
      by (inl e)       = inl (cong inr e)
      by (inr (inl e)) = inr (inr (inr (inl (cong inr e))))
      by (inr (inr e)) = inr (inl (cong inr e))
    go (inr i) (inr j) (inr k) (inr l) p q s t = by (thin-three xs a h i j k l p q s t)
      where
      by : Repeated i j k l → Repeated (inr i) (inr j) (inr k) (inr l)
      by (inl e)                         = inl (cong inr e)
      by (inr (inl e))                   = inr (inl (cong inr e))
      by (inr (inr (inl e)))             = inr (inr (inl (cong inr e)))
      by (inr (inr (inr (inl e))))       = inr (inr (inr (inl (cong inr e))))
      by (inr (inr (inr (inr (inl e))))) = inr (inr (inr (inr (inl (cong inr e)))))
      by (inr (inr (inr (inr (inr e))))) = inr (inr (inr (inr (inr (cong inr e)))))

  three-thin : (xs : Family X n) (a : A) → Three xs a → Thin xs a
  three-thin {zero}  _        a h = tt
  three-thin {suc n} (xs , x) a h = three-thin xs a (λ i j k l p q s t → down (h (inr i) (inr j) (inr k) (inr l) p q s t)) , two-rare (met-with xs x) a two
    where
    down : {i j k l : Var n} → Repeated (inr i) (inr j) (inr k) (inr l) → Repeated i j k l
    down (inl e)                         = inl (inr-same e)
    down (inr (inl e))                   = inr (inl (inr-same e))
    down (inr (inr (inl e)))             = inr (inr (inl (inr-same e)))
    down (inr (inr (inr (inl e))))       = inr (inr (inr (inl (inr-same e))))
    down (inr (inr (inr (inr (inl e))))) = inr (inr (inr (inr (inl (inr-same e)))))
    down (inr (inr (inr (inr (inr e))))) = inr (inr (inr (inr (inr (inr-same e)))))
    newest : {i j k : Var n} → Repeated (inl tt) (inr i) (inr j) (inr k) → (i ≡ j) ⊎ ((j ≡ k) ⊎ (i ≡ k))
    newest (inl e)                         = ⊥-elim (inl≢inr e)
    newest (inr (inl e))                   = ⊥-elim (inl≢inr e)
    newest (inr (inr (inl e)))             = ⊥-elim (inl≢inr e)
    newest (inr (inr (inr (inl e))))       = inl (inr-same e)
    newest (inr (inr (inr (inr (inl e))))) = inr (inr (inr-same e))
    newest (inr (inr (inr (inr (inr e))))) = inr (inl (inr-same e))
    two : Two (met-with xs x) a
    two i j k p q s = let p′ , t = out-of-met xs x i a p in newest (h (inl tt) (inr i) (inr j) (inr k) t p′ (fst (out-of-met xs x j a q)) (fst (out-of-met xs x k a s)))

  -- union + pairs = singles + triples just when nothing is in four members.
  exact : (xs : Family X n) (us : List A) → Listing d (Some xs) us → (size us + pairs xs ≡ singles xs + triples xs) ⇔ ((a : A) → Three xs a)
  exact xs us U = (λ e a → thin-three xs a (exact-thin xs us U e a)) , λ h → thin-exact xs us U (λ a → three-thin xs a (h a))
