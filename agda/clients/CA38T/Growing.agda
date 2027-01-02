{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38T, a page has at most as many rows as the transitions that were made for it, with either
-- store (`no-more-rows`). CA20J has this for a whole search from its beginning. Here it is for one
-- request to any session, so it compares the numbers of two pages that follow each other.
module CA38T.Growing where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import Agda.Builtin.Nat using (_-_)
open import CA11F.Machine using (length; onto)
open import CA11J.Rounds
open import CA11J.RoundsStores using (Keeping; list; compressed; SessionIn; sessionᶜ; resumedᶜ)
open import CA14G.Machine using (Waiting; item; module Keep)
open import CA20I.Counting using (Reply; reply; more-counted; ask-counted; Stopped; _with-unspent_; counted-from)
open import CA19J.Runs using (≤-trans)
open import CA21A.Counting
open import CA11C.Compressed using (at)
import CA17D.Machine as C
open Keep using (Search; search′; state; latest; now′; advance; advanceC; opened)
open Stopped
open Reply

private variable
  A : Set

private
  +-zero : (m : Nat) → m + 0 ≡ m
  +-zero zero    = refl
  +-zero (suc m) = cong suc (+-zero m)

  +-suc : (m n : Nat) → m + suc n ≡ suc (m + n)
  +-suc zero    n = refl
  +-suc (suc m) n = cong suc (+-suc m n)

  length-onto : (vs ys : List A) → length (onto vs ys) ≡ length vs + length ys
  length-onto []       ys = refl
  length-onto (x ∷ vs) ys = trans (length-onto vs (x ∷ ys)) (+-suc (length vs) (length ys))

  in-order : (vs : List A) → length (onto vs []) ≡ length vs
  in-order vs = trans (length-onto vs []) (+-zero (length vs))

  up : (a : Nat) → a ≤ suc a
  up a = ≤-suc a a (≤-refl a)

  -- One transition more in the quota
  one-more : (a b q : Nat) → a ≤ b + q → a ≤ b + suc q
  one-more a b q p = subst (a ≤_) (sym (+-suc b q)) (≤-trans a (b + q) (suc (b + q)) p (up (b + q)))

  one-row : (a b b′ q : Nat) → b′ ≡ suc b → a ≤ b′ + q → a ≤ b + suc q
  one-row a b b′ q e p = subst (a ≤_) (sym (+-suc b q)) (subst (λ b′ → a ≤ b′ + q) e p)

  taken : (a r q : Nat) → a + r ≤ q → a ≤ q - r
  taken a zero    q       p = subst (_≤ q) (+-zero a) p
  taken a (suc r) zero    p = ⊥-elim (subst (_≤ 0) (+-suc a r) p)
  taken a (suc r) (suc q) p = taken a r q (subst (_≤ suc q) (+-suc a r) p)

  ----------------------------------------------------------------------
  -- The list

  rows-of : Search A → Nat
  rows-of s = length (latest (now′ s))

  as-many : (d : Maybe Bool) (vs : List A) (ws : List (Waiting A)) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A) (k : List _)
          → length (latest (advanceC d vs ws n δ i l r k)) ≡ length vs
  as-many (just false) vs ws n       δ i l r k = refl
  as-many (just true)  vs ws n       δ i l r k = refl
  as-many nothing      vs ws zero    δ i l r k = refl
  as-many nothing      vs ws (suc n) δ i l r k = refl

  total : (k q : Nat) → Search A → Nat
  total k q s = rows-of (stopped (ask-counted k q s)) + unspent (ask-counted k q s)

  in-all : (k q : Nat) (s : Search A) → total k q s ≤ rows-of s + q
  in-all zero    q       s                            = ≤-refl (rows-of s + q)
  in-all (suc k) zero    s                            = ≤-refl (rows-of s + 0)
  in-all (suc k) (suc q) (search′ g (state vs [] [])) = ≤-refl (length vs + suc q)
  in-all (suc k) (suc q) (search′ g (state vs [] ws@(_ ∷ _)))                 = one-more (total (suc k) q (search′ (by-one g) (state vs (opened g ws []) []))) (length vs) q (in-all (suc k) q (search′ (by-one g) (state vs (opened g ws []) [])))
  in-all (suc k) (suc q) (search′ g (state vs (item n δ (ret v) ∷ p) ws))        = one-row (total k q (search′ g (advance vs ws n δ (ret v) p))) (length vs) (suc (length vs)) q refl (in-all k q (search′ g (advance vs ws n δ (ret v) p)))
  in-all (suc k) (suc q) (search′ g (state vs (item n δ (choice i l r) ∷ p) ws)) =
    one-more (total (suc k) q (search′ g (advance vs ws n δ (choice i l r) p))) (length vs) q (subst (λ b → total (suc k) q (search′ g (advance vs ws n δ (choice i l r) p)) ≤ b + q) (as-many (decided i δ) vs ws n δ i l r p) (in-all (suc k) q (search′ g (advance vs ws n δ (choice i l r) p))))
  in-all (suc k) (suc q) (search′ g (state vs (item n δ fail ∷ p) ws))           = one-more (total (suc k) q (search′ g (advance vs ws n δ (fail) p))) (length vs) q (in-all (suc k) q (search′ g (advance vs ws n δ (fail) p)))

  ----------------------------------------------------------------------
  -- The compressed store

  rows-ofᶜ : C.Search A → Nat
  rows-ofᶜ s = length (C.latest (C.now′ s))

  as-manyᶜ : (d : Maybe Bool) (vs : List A) (ws : List (C.Waiting A)) (n : Nat) (t : _) (i : ID) (l r : Tree A) (k : List _)
           → length (C.latest (C.advanceC d vs ws n t i l r k)) ≡ length vs
  as-manyᶜ (just false) vs ws n       t i l r k = refl
  as-manyᶜ (just true)  vs ws n       t i l r k = refl
  as-manyᶜ nothing      vs ws zero    t i l r k = refl
  as-manyᶜ nothing      vs ws (suc n) t i l r k = refl

  totalᶜ : (k q : Nat) → C.Search A → Nat
  totalᶜ k q s = rows-ofᶜ (stoppedᶜ (ask-countedᶜ k q s)) + restᶜ (ask-countedᶜ k q s)

  in-allᶜ : (k q : Nat) (s : C.Search A) → totalᶜ k q s ≤ rows-ofᶜ s + q
  in-allᶜ zero    q       s                                = ≤-refl (rows-ofᶜ s + q)
  in-allᶜ (suc k) zero    s                                = ≤-refl (rows-ofᶜ s + 0)
  in-allᶜ (suc k) (suc q) (C.search′ g (C.state vs [] [])) = ≤-refl (length vs + suc q)
  in-allᶜ (suc k) (suc q) (C.search′ g (C.state vs [] ws@(_ ∷ _)))                   = one-more (totalᶜ (suc k) q (C.search′ (by-one g) (C.state vs (C.opened g ws []) []))) (length vs) q (in-allᶜ (suc k) q (C.search′ (by-one g) (C.state vs (C.opened g ws []) [])))
  in-allᶜ (suc k) (suc q) (C.search′ g (C.state vs (C.item n t (ret v) ∷ p) ws))        = one-row (totalᶜ k q (C.search′ g (C.advance vs ws n t (ret v) p))) (length vs) (suc (length vs)) q refl (in-allᶜ k q (C.search′ g (C.advance vs ws n t (ret v) p)))
  in-allᶜ (suc k) (suc q) (C.search′ g (C.state vs (C.item n t (choice i l r) ∷ p) ws)) =
    one-more (totalᶜ (suc k) q (C.search′ g (C.advance vs ws n t (choice i l r) p))) (length vs) q (subst (λ b → totalᶜ (suc k) q (C.search′ g (C.advance vs ws n t (choice i l r) p)) ≤ b + q) (as-manyᶜ (at t i) vs ws n t i l r p) (in-allᶜ (suc k) q (C.search′ g (C.advance vs ws n t (choice i l r) p))))
  in-allᶜ (suc k) (suc q) (C.search′ g (C.state vs (C.item n t fail ∷ p) ws))           = one-more (totalᶜ (suc k) q (C.search′ g (C.advance vs ws n t (fail) p))) (length vs) q (in-allᶜ (suc k) q (C.search′ g (C.advance vs ws n t (fail) p)))

  paused-list : (q : Nat) (a : Stopped A) → rows-of (stopped a) + unspent a ≤ q → length (answers-given (counted-from q a)) ≤ transitions (counted-from q a)
  paused-list q (search′ _ (state vs ps ws) with-unspent r) p = subst (_≤ q - r) (sym (in-order vs)) (taken (length vs) r q p)

  pausedᶜ : (q : Nat) (a : Stoppedᶜ A) → rows-ofᶜ (stoppedᶜ a) + restᶜ a ≤ q → length (answers-in (counted-fromᶜ q a)) ≤ transitions-in (counted-fromᶜ q a)
  pausedᶜ q (C.search′ _ (C.state vs ps ws) with-restᶜ r) p = subst (_≤ q - r) (sym (in-order vs)) (taken (length vs) r q p)

opaque
  unfolding more-counted more-countedᶜ from-list

  private
    from-the-list : (r : Reply A) → length (answers-given r) ≤ transitions r → length (answers-in (from-list r)) ≤ transitions-in (from-list r)
    from-the-list (reply _ _ _) p = p

  no-more-rows : (h : Keeping) (r : Request) (x : SessionIn h A) → length (answers-in (more-counted-in h r x)) ≤ transitions-in (more-counted-in h r x)
  no-more-rows list       (k answers-within q) s@(session ps ws) = from-the-list (more-counted (k answers-within q) s) (paused-list q (ask-counted k q (resumed s)) (in-all k q (resumed s)))
  no-more-rows compressed (k answers-within q) x@(sessionᶜ ps ws) = pausedᶜ q (ask-countedᶜ k q (resumedᶜ x)) (in-allᶜ k q (resumedᶜ x))
