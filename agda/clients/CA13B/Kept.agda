{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13B, what is kept at a pause: as many pending items as in CA11F, and in their
-- stores at most two nodes for each decision that the list machine has there. Both sides
-- are counted item by item. Cells that items share are counted for each of them.
module CA13B.Kept where

open import Kics.Base
open import Kics.Bag using (trans; subst)
open import Kics.Runtime
open import CA10E.Budgets using (≤-trans)
open import CA11C.Compressed using (Trie; leaf; at; put)
open import CA11C.Size using (nodes; put-nodes; +-mono)
open import CA11F.Machine as L using (length)
import CA11F.Work as LW
open import CA13B.Machine
open import CA13B.Simulation

private variable
  A : Set

twice : Nat → Nat
twice zero    = zero
twice (suc n) = suc (suc (twice n))

twice-+ : (a b : Nat) → twice a + twice b ≡ twice (a + b)
twice-+ zero    b = refl
twice-+ (suc a) b with twice a + twice b | twice-+ a b
... | _ | refl = refl

store-nodes : List (Item A) → Nat
store-nodes []               = 0
store-nodes (item _ t _ ∷ k) = nodes t + store-nodes k

bindings : List (L.Item A) → Nat
bindings []                 = 0
bindings (L.item _ δ _ ∷ h) = length δ + bindings h

Small : List (Item A) → List (L.Item A) → Set
Small []               []                 = ⊤
Small (item _ t _ ∷ k) (L.item _ δ _ ∷ h) = (nodes t ≤ twice (length δ)) × Small k h
Small []               (_ ∷ _)            = ⊥
Small (_ ∷ _)          []                 = ⊥

private
  one-more : (t : Trie Bool) (δ : Decisions) (i : ID) (b : Bool) → nodes t ≤ twice (length δ) → nodes (put i b t) ≤ twice (length ((i , b) ∷ δ))
  one-more t δ i b p = ≤-trans (nodes (put i b t)) (2 + nodes t) (twice (suc (length δ))) (put-nodes i b t) p

  advance-small  : (vs : List A) (s : Status) (n : Nat) (t : Trie Bool) (δ : Decisions) → ((j : ID) → at t j ≡ decided j δ) → nodes t ≤ twice (length δ) → (x : Tree A)
                 → (k : List (Item A)) (h : List (L.Item A)) → Small k h → Small (frontier (advance vs s n t x k)) (L.frontier (L.advance vs s n δ x h))
  advanceC-small : (d : Maybe Bool) (vs : List A) (s : Status) (n : Nat) (t : Trie Bool) (δ : Decisions) → nodes t ≤ twice (length δ) → (i : ID) (l r : Tree A)
                 → (k : List (Item A)) (h : List (L.Item A)) → Small k h → Small (frontier (advanceC d vs s n t i l r k)) (L.frontier (L.advanceC d vs s n δ i l r h))
  advance-small vs s n t δ a p (ret v)        k h e = e
  advance-small vs s n t δ a p (choice i l r) k h e =
    subst (λ d → Small (frontier (advanceC (at t i) vs s n t i l r k)) (L.frontier (L.advanceC d vs s n δ i l r h))) (a i) (advanceC-small (at t i) vs s n t δ p i l r k h e)
  advance-small vs s n t δ a p fail           k h e = e
  advanceC-small (just false) vs s n       t δ p i l r k h e = p , e
  advanceC-small (just true)  vs s n       t δ p i l r k h e = p , e
  advanceC-small nothing      vs s zero    t δ p i l r k h e = e
  advanceC-small nothing      vs s (suc n) t δ p i l r k h e = one-more t δ i false p , one-more t δ i true p , e

resume-small : (q : Nat) (σ : State A) (ρ : L.State A) → σ ≈ ρ → Small (frontier σ) (L.frontier ρ) → Small (frontier (resume q σ)) (L.frontier (L.resume q ρ))
resume-small zero    σ                             ρ                                    e p = p
resume-small (suc q) (state vs s [])               (L.state .vs .s [])                  (alike refl refl e) p = tt
resume-small (suc q) (state vs s (item n t x ∷ k)) (L.state .vs .s (L.item .n δ .x ∷ h)) (alike refl refl (refl , a , refl , e)) (p , ps) =
  resume-small q (advance vs s n t x k) (L.advance vs s n δ x h) (advance-alike vs s n t δ a x k h e) (advance-small vs s n t δ a p x k h ps)
resume-small (suc q) (state vs s [])               (L.state _ _ (_ ∷ _))                (alike _ _ ())
resume-small (suc q) (state vs s (_ ∷ _))          (L.state _ _ [])                     (alike _ _ ())

all-small : (k : List (Item A)) (h : List (L.Item A)) → Small k h → store-nodes k ≤ twice (bindings h)
all-small []               []                 e       = tt
all-small (item _ t _ ∷ k) (L.item _ δ _ ∷ h) (p , e) =
  subst (nodes t + store-nodes k ≤_) (twice-+ (length δ) (bindings h)) (+-mono (nodes t) (twice (length δ)) (store-nodes k) (twice (bindings h)) p (all-small k h e))

-- At every pause of a run from the root.
kept≤ : (q n : Nat) (x : Tree A) → store-nodes (frontier (resume q (start n leaf x))) ≤ twice (bindings (L.frontier (L.resume q (L.start n [] x))))
kept≤ q n x = all-small _ _ (resume-small q (start n leaf x) (L.start n [] x) (opened n x) (tt , tt))

pending≤fuel : (q n : Nat) (x : Tree A) → pending (resume q (start n leaf x)) ≤ suc n
pending≤fuel q n x = subst (_≤ suc n) (sym′ (same-pending _ _ (resume-alike q _ _ (opened n x)))) (LW.pending≤fuel q n [] x)
  where
  sym′ : {a b : Nat} → a ≡ b → b ≡ a
  sym′ refl = refl
