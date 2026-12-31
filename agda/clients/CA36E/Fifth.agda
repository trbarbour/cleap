{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36E, the theorem about numbers. For any family of members that each show finitely many things:
--
--   all single members and all triples together  ≤  the union, all pairs and all fours together,
--
-- and the two sides are equal just when nothing is shown by five different members. Nothing is subtracted in it. It goes
-- as in CA33D.Fourth: the members are added one after the other, and what the new one has in common with the earlier ones is a
-- family of its own. For that one CA33D's theorem says all: its triples are the fours with the new member.
module CA36E.Fifth where

open import Kics.Base
open import Kics.Bag using (Discrete ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (# ; _⊕_ ; arrange ; +-mono ; +-comm ; reflexive ; ≤-cancel ; +-cancel)
open import CA13H.Language using (Var ; _⇔_)
open import CA15C.Finite using (size)
open import CA28P.Lists using (Listing)
open import CA29D.Exact using (listing-as) renaming (module General to Pairs)
open import CA29D.Forest using (Family ; at ; module Sums)
open import CA33D.Fourth using (module AllTriples) renaming (module General to Fourth)

private variable
  n : Nat

module AllFours {X : Set} (meet : X → X → X) (number : X → Nat) where
  open Sums meet number using (met-with)
  open AllTriples meet number using (triples)

  fours : Family X n → Nat
  fours {zero}  _        = 0
  fours {suc n} (xs , x) = fours xs + triples (met-with xs x)

module General {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
               (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
               (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Sums meet number using (singles ; pairs ; with-each ; met-with)
  open AllFours meet number public
  open Pairs d Shows listed meet meet-exact number number-right using (Some ; union ; shared ; one-step ; no-members)
  open Fourth d Shows listed meet meet-exact number number-right using (triples ; at-met ; singles-met ; some-met ; never-above ; Thin ; thin-exact ; exact-thin ; thin-three ; three-thin)

  private
    K : (xs : Family X n) (x : X) → Nat
    K xs x = size (fst (shared xs x))

    is-union : (xs : Family X n) (x : X) → Listing d (Some (met-with xs x)) (fst (shared xs x))
    is-union xs x = listing-as d (fst (shared xs x)) (some-met xs x) (snd (shared xs x))

    -- Both sides for one member more, with what it shares on each side
    left-side : (s x t p k : Nat) → ((s + x) + (t + p)) + k ≡ ((s + t) + (k + p)) + x
    left-side s x t p k = arrange (s ∷ x ∷ t ∷ p ∷ k ∷ []) (((# 0 ⊕ # 1) ⊕ (# 2 ⊕ # 3)) ⊕ # 4) (((# 0 ⊕ # 2) ⊕ (# 4 ⊕ # 3)) ⊕ # 1) refl

    right-side : (u v k p w q t x : Nat) → u + k ≡ v + x → ((u + (p + w)) + (q + t)) + k ≡ (((v + p) + q) + (w + t)) + x
    right-side u v k p w q t x e = trans (arrange (u ∷ p ∷ w ∷ q ∷ t ∷ k ∷ []) (((# 0 ⊕ (# 1 ⊕ # 2)) ⊕ (# 3 ⊕ # 4)) ⊕ # 5) ((# 0 ⊕ # 5) ⊕ ((# 1 ⊕ # 2) ⊕ (# 3 ⊕ # 4))) refl)
      (trans (cong (_+ ((p + w) + (q + t))) e) (arrange (v ∷ x ∷ p ∷ w ∷ q ∷ t ∷ []) ((# 0 ⊕ # 1) ⊕ ((# 2 ⊕ # 3) ⊕ (# 4 ⊕ # 5))) ((((# 0 ⊕ # 2) ⊕ # 4) ⊕ (# 3 ⊕ # 5)) ⊕ # 1) refl))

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

  module _ {n : Nat} (xs : Family X n) (x : X) (us : List A) (U : Listing d (Some {suc n} (xs , x)) us) where
    private
      V = fst (union xs)
      W = with-each xs x
      T = triples (met-with xs x)

      -- CA33D's inequality for what the new member shares
      within : K xs x + pairs (met-with xs x) ≤ W + T
      within = subst (λ w → K xs x + pairs (met-with xs x) ≤ w + T) (singles-met xs x) (never-above (met-with xs x) (fst (shared xs x)) (is-union xs x))

      A₀ = singles xs + triples xs
      B₀ = (size V + pairs xs) + fours xs
      A₁ = K xs x + pairs (met-with xs x)

      lhs = left-side (singles xs) (number x) (triples xs) (pairs (met-with xs x)) (K xs x)
      rhs = right-side (size us) (size V) (K xs x) (pairs xs) W (fours xs) T (number x) (one-step xs x us U)

    one-more-below : singles xs + triples xs ≤ (size V + pairs xs) + fours xs → singles {suc n} (xs , x) + triples {suc n} (xs , x) ≤ (size us + pairs {suc n} (xs , x)) + fours {suc n} (xs , x)
    one-more-below h = drop (K xs x) ((singles xs + number x) + (triples xs + pairs (met-with xs x))) ((size us + (pairs xs + W)) + (fours xs + T)) (subst (_≤ ((size us + (pairs xs + W)) + (fours xs + T)) + K xs x) (sym lhs)
      (subst ((A₀ + A₁) + number x ≤_) (sym rhs)
        (+-mono (A₀ + A₁) (B₀ + (W + T)) (number x) (number x) (+-mono A₀ B₀ A₁ (W + T) h within) (≤-refl (number x)))))

    one-more-exact : singles xs + triples xs ≡ (size V + pairs xs) + fours xs → ((a : A) → Thin (met-with xs x) a) →
                     singles {suc n} (xs , x) + triples {suc n} (xs , x) ≡ (size us + pairs {suc n} (xs , x)) + fours {suc n} (xs , x)
    one-more-exact h r = drop≡ (K xs x) (trans lhs (trans (cong (_+ number x) (both h
      (trans (thin-exact (met-with xs x) (fst (shared xs x)) (is-union xs x) r) (cong (_+ T) (singles-met xs x))))) (sym rhs)))

    exact-parts : singles xs + triples xs ≤ (size V + pairs xs) + fours xs → singles {suc n} (xs , x) + triples {suc n} (xs , x) ≡ (size us + pairs {suc n} (xs , x)) + fours {suc n} (xs , x) →
                  (singles xs + triples xs ≡ (size V + pairs xs) + fours xs) × ((a : A) → Thin (met-with xs x) a)
    exact-parts h e = fst tight , exact-thin (met-with xs x) (fst (shared xs x)) (is-union xs x) (trans (snd tight) (cong (_+ T) (sym (singles-met xs x))))
      where
      tight = each-tight A₀ B₀ A₁ (W + T) h within (drop≡ (number x) (trans (sym lhs) (trans (cong (_+ K xs x) e) rhs)))

  ----------------------------------------------------------------------
  -- 1. The inequality

  never-below : (xs : Family X n) (us : List A) → Listing d (Some xs) us → singles xs + triples xs ≤ (size us + pairs xs) + fours xs
  never-below {zero}  _        us U = tt
  never-below {suc n} (xs , x) us U = one-more-below xs x us U (never-below xs (fst (union xs)) (snd (union xs)))

  ----------------------------------------------------------------------
  -- 2. When it is an equation: the new member shares nothing with four earlier ones together

  Thin₅ : Family X n → A → Set
  Thin₅ {zero}  _        a = ⊤
  Thin₅ {suc n} (xs , x) a = Thin₅ xs a × Thin (met-with xs x) a

  exact₅ : (xs : Family X n) (us : List A) → Listing d (Some xs) us → ((a : A) → Thin₅ xs a) → singles xs + triples xs ≡ (size us + pairs xs) + fours xs
  exact₅ {zero}  _        us U h = sym (trans (cong (λ u → (u + 0) + 0) (no-members us U)) refl)
  exact₅ {suc n} (xs , x) us U h = one-more-exact xs x us U (exact₅ xs (fst (union xs)) (snd (union xs)) (λ a → fst (h a))) (λ a → snd (h a))

  thin₅-if-exact : (xs : Family X n) (us : List A) → Listing d (Some xs) us → singles xs + triples xs ≡ (size us + pairs xs) + fours xs → (a : A) → Thin₅ xs a
  thin₅-if-exact {zero}  _        us U e a = tt
  thin₅-if-exact {suc n} (xs , x) us U e a = let V , L = union xs ; r , h = exact-parts xs x us U (never-below xs V L) e in thin₅-if-exact xs V L r a , h a

  -- If the new member doesn't show it, then none of what it shares does.
  thin-met : (xs : Family X n) (x : X) (a : A) → (Shows x a → Thin xs a) → Thin (met-with xs x) a
  thin-met xs x a h = three-thin (met-with xs x) a λ i j k l p q r s →
    let of m w = fst (meet-exact (at xs m) x a) (subst (λ y → Shows y a) (at-met xs x m) w)
    in thin-three xs a (h (snd (of i p))) i j k l (fst (of i p)) (fst (of j q)) (fst (of k r)) (fst (of l s))
