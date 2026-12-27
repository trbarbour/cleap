{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28O: a search after some decisions is the search of the query with the decisions
-- taken, for every tree and every fuel. And the tree of a guard with the decisions taken is
-- the tree of the guard whose numbers have them taken.
module CA28O.PresetRight where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run)
open import Kics.Types
open import Link.Read using (Envᴸ; valueᴸ)
open import Meaning.Demand using (Ctx)
open import CA15E.Assignments using (same-key; key-itself)
open import CA15E.Prune using (erase)
open import CA18B.Hints renaming (plain to unhinted)
open import CA18B.Justified using (erased; plain-erased)
open import CA19F.Program using (Point)
open import CA27B.Right using (guard-at)
open import CA28O.Preset

private variable
  A B : Set
  Γ : Ctx

------------------------------------------------------------------------
-- 1. Any tree. `ε` are the decisions of the search, and they are about other keys.

private
  first-of : Maybe Bool → Maybe Bool → Maybe Bool
  first-of (just b) _ = just b
  first-of nothing  c = c

  decided-both : (i : ID) (ε δ : Decisions) → decided i (ε ++ δ) ≡ first-of (decided i ε) (decided i δ)
  decided-both i []            δ = refl
  decided-both i ((j , b) ∷ ε) δ with sameID i j
  ... | true  = refl
  ... | false = decided-both i ε δ

  Apart : Decisions → Decisions → Set
  Apart ε δ = (i : ID) (b : Bool) → decided i δ ≡ just b → decided i ε ≡ nothing

  no-just : {b : Bool} → _≡_ {A = Maybe Bool} nothing (just b) → ⊥
  no-just ()

  apart-more : (i : ID) (b : Bool) (ε δ : Decisions) → decided i δ ≡ nothing → Apart ε δ → Apart ((i , b) ∷ ε) δ
  apart-more i b ε δ o h j c d with sameID j i | same-key j i
  ... | false | _ = h j c d
  ... | true  | s = ⊥-elim (no-just (trans (sym o) (subst (λ i → decided i δ ≡ just c) (s refl) d)))

  join-both : {o o′ p p′ : Outcome A} → o ≡ o′ → p ≡ p′ → join o p ≡ join o′ p′
  join-both refl refl = refl

module _ (δ : Decisions) where

  private
    moved  : (m : Nat) (ε : Decisions) (T : Tree A) → Apart ε δ → search m (ε ++ δ) T ≡ search m ε (tree-after δ T)
    movedC : (c : Maybe Bool) (m : Nat) (ε : Decisions) (i : ID) (l r : Tree A) → decided i δ ≡ c → Apart ε δ
           → searchC (first-of (decided i ε) c) m (ε ++ δ) i l r ≡ search m ε (pick c (tree-after δ l) (tree-after δ r) (choice i (tree-after δ l) (tree-after δ r)))
    movedO : (d : Maybe Bool) (m : Nat) (ε : Decisions) (i : ID) (l r : Tree A) → decided i δ ≡ nothing → Apart ε δ
           → searchC (first-of d nothing) m (ε ++ δ) i l r ≡ searchC d m ε i (tree-after δ l) (tree-after δ r)
    moved m ε (ret v)        h = refl
    moved m ε fail           h = refl
    moved m ε (choice i l r) h = trans (cong (λ c → searchC c m (ε ++ δ) i l r) (decided-both i ε δ)) (movedC (decided i δ) m ε i l r refl h)
    movedC (just false) m ε i l r o h = trans (cong (λ d → searchC (first-of d (just false)) m (ε ++ δ) i l r) (h i false o)) (moved m ε l h)
    movedC (just true)  m ε i l r o h = trans (cong (λ d → searchC (first-of d (just true)) m (ε ++ δ) i l r) (h i true o)) (moved m ε r h)
    movedC nothing      m ε i l r o h = movedO (decided i ε) m ε i l r o h
    movedO (just false) m       ε i l r o h = moved m ε l h
    movedO (just true)  m       ε i l r o h = moved m ε r h
    movedO nothing      zero    ε i l r o h = refl
    movedO nothing      (suc m) ε i l r o h = join-both (moved m ((i , false) ∷ ε) l (apart-more i false ε δ o h)) (moved m ((i , true) ∷ ε) r (apart-more i true ε δ o h))

  -- The whole outcome: answers, order, repetitions and status
  same-search : (m : Nat) (T : Tree A) → search m δ T ≡ search m [] (tree-after δ T)
  same-search m T = moved m [] T λ _ _ _ → refl

------------------------------------------------------------------------
-- 2. The tree of a guard

  private
    pick-map : (f : A → B) (c : Maybe Bool) {l r x : A} {l′ r′ x′ : B} → f l ≡ l′ → f r ≡ r′ → f x ≡ x′ → f (pick c l r x) ≡ pick c l′ r′ x′
    pick-map f (just false) p q s = p
    pick-map f (just true)  p q s = q
    pick-map f nothing      p q s = s

    choices : {i : ID} {l l′ r r′ : Tree A} → l ≡ l′ → r ≡ r′ → choice i l r ≡ choice i l′ r′
    choices refl refl = refl

    after-bind : (T : Tree A) (f g : A → Tree B) → ((x : A) → tree-after δ (f x) ≡ g x) → tree-after δ (T >>=ᵀ f) ≡ (tree-after δ T >>=ᵀ g)
    after-bind (ret v)        f g h = h v
    after-bind fail           f g h = refl
    after-bind (choice i l r) f g h = sym (pick-map (_>>=ᵀ g) (decided i δ) (sym L) (sym R) (choices (sym L) (sym R)))
      where
      L = after-bind l f g h
      R = after-bind r f g h

    after-nat : (a : Natᴸ) → observeNat (resolve δ a) ≡ tree-after δ (observeNat a)
    after-nat zeroᴸ           = refl
    after-nat failᴺ           = refl
    after-nat (sucᴸ a)        = trans (cong (_>>=ᵀ _) (after-nat a)) (sym (after-bind (observeNat a) _ _ λ _ → refl))
    after-nat (choiceᴺ i l r) = pick-map observeNat (decided i δ) (after-nat l) (after-nat r) (choices (after-nat l) (after-nat r))

    after-pair : (p : Pairᴸ) → observePair (resolve-pair δ p) ≡ tree-after δ (observePair p)
    after-pair (pairᴸ a b)     = trans (cong (_>>=ᵀ _) (after-nat a)) (sym (after-bind (observeNat a) _ _ λ x →
      trans (after-bind (observeNat b) _ _ λ _ → refl) (cong (_>>=ᵀ _) (sym (after-nat b)))))
    after-pair failᴾ           = refl
    after-pair (choiceᴾ i l r) = pick-map observePair (decided i δ) (after-pair l) (after-pair r) (choices (after-pair l) (after-pair r))

  private
    module _ (γ : Envᴸ Γ) (T T′ : Tree A) (same : T′ ≡ tree-after δ T) where

      γ′ = resolve-all δ Γ γ

      -- Without hints the list of keys has no part in it.
      list′ : Left → List (Item Γ) → Tree A
      list′ o us = erase (items-tree γ′ [] T′ o us)
      number′ : Left → Natᴸ → List (Item Γ) → Tree A
      number′ o a us = erase (number-tree γ′ [] T′ o a us)

      after-items  : (o : Left) (us : List (Item Γ)) → list′ o us ≡ tree-after δ (erase (items-tree γ [] T o us))
      after-number : (o : Left) (a : Natᴸ) (us : List (Item Γ)) → number′ o (resolve δ a) us ≡ tree-after δ (erase (number-tree γ [] T o a us))
      after-items (just zero)    [] = trans (plain-erased γ′ [] T′ T′) (trans same (cong (tree-after δ) (sym (plain-erased γ [] T T))))
      after-items (just (suc _)) [] = refl
      after-items nothing        [] = refl
      after-items o (unit ∷ us) = after-items (less-one o) us
      after-items o (at x ∷ us) = trans (cong (λ a → number′ o a us) (value-after δ γ x)) (after-number o (valueᴸ x γ) us)
      after-number o zeroᴸ           us = after-items o us
      after-number o (sucᴸ a)        us = after-number (less-one o) a us
      after-number o failᴺ           us = refl
      after-number o (choiceᴺ i l r) us = pick-map (λ a → number′ o a us) (decided i δ) (after-number o l us) (after-number o r us) (choices (after-number o l us) (after-number o r us))

  after-guard : (t : Nat) (P : Point) → guard-at t (resolve-point δ P) ≡ tree-after δ (guard-at t P)
  after-guard t P = trans (sym (erased (Point.sum P) (Point.supply P) t ns q []))
    (trans (after-items (Point.numbers P) (observePair (Point.after P)) (observePair q) (after-pair (Point.after P)) (just t) (items (Point.sum P)))
           (cong (tree-after δ) (erased (Point.sum P) (Point.supply P) t (Point.numbers P) (Point.after P) [])))
    where
    ns = resolve-all δ (Point.scope P) (Point.numbers P)
    q = resolve-pair δ (Point.after P)
