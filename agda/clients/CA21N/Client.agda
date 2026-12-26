{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21N, a client that uses the certificate. It takes every answer of the first number and
-- gives each the same limit for the second one. If the source says that the draws are separate,
-- the second number is searched once. Otherwise it is searched again each time, by the ordinary
-- search. The result is the same either way, for every program that translates the source.
module CA21N.Client where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime
open import Kics.Supplies using (_occurs-in_)
open import Kics.Types
open import Meaning.Demand using (Ctx ; nat ; _⊗_ ; Exp)
open import Link.Read using (Envᴸ ; insideᴺ)
open import Link.States using (sameID-true)
open import Link.Translate using (Tr)
open import CA13I.Keys using (keys ; Agree ; agree-refl ; agree-left ; agree-right ; agree-++ ; same-search)
open import CA21N.Split

private variable
  A B : Set

-- The first number's search, with the work of a client at each answer
at-answers  : (Decisions → A → Outcome B) → Nat → Decisions → Tree A → Outcome B
at-answersC : (Decisions → A → Outcome B) → Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → Outcome B
at-answers h n δ (ret a)        = h δ a
at-answers h n δ (choice i l r) = at-answersC h (decided i δ) n δ i l r
at-answers h n δ fail           = outcome [] exhausted
at-answersC h (just false) n       δ i l r = at-answers h n δ l
at-answersC h (just true)  n       δ i l r = at-answers h n δ r
at-answersC h nothing      zero    δ i l r = outcome [] cut
at-answersC h nothing      (suc n) δ i l r = join (at-answers h n ((i , false) ∷ δ) l) (at-answers h n ((i , true) ∷ δ) r)

each-with : A → Outcome B → Outcome (A × B)
each-with a (outcome bs s) = outcome (go bs) s
  where
  go : List _ → List _
  go []       = []
  go (b ∷ bs) = (a , b) ∷ go bs

-- `n` is the limit for the first number, and `m` the one for each second number.
again shared-once : Nat → Nat → Decisions → Tree A → Tree B → Outcome (A × B)
again       n m δ t u = at-answers (λ ε a → each-with a (search m ε u)) n δ t
shared-once n m δ t u = shareᴸ (search m δ u) λ o → at-answers (λ _ a → each-with a o) n δ t

private
  no-longer : (i j : ID) (b : Bool) (δ : Decisions) → (i ≡ j → ⊥) → decided i δ ≡ decided i ((j , b) ∷ δ)
  no-longer i j b δ ne with sameID i j in e
  ... | true  = ⊥-elim (ne (sameID-true i j e))
  ... | false = refl

  unseen : (u : Tree B) (j : ID) (b : Bool) {δ ε : Decisions} → (j occurs-in u → ⊥) → Agree (keys u) δ ε → Agree (keys u) δ ((j , b) ∷ ε)
  unseen (ret _)        j b no a       = tt
  unseen (choice i l r) j b {δ} {ε} no (e , a) = trans e (no-longer i j b ε (λ q → no (inl (sym q)))) ,
    agree-++ (keys l) (keys r) (unseen l j b (λ o → no (inr (inl o))) (agree-left (keys l) (keys r) a)) (unseen r j b (λ o → no (inr (inr o))) (agree-right (keys l) (keys r) a))
  unseen fail           j b no a       = tt

  joined : {o o′ p p′ : Outcome A} → o ≡ o′ → p ≡ p′ → join o p ≡ join o′ p′
  joined refl refl = refl

  same-each  : (n m : Nat) (δ₀ δ : Decisions) (t : Tree A) (u : Tree B) → Separate t u → Agree (keys u) δ₀ δ
             → at-answers (λ _ a → each-with a (search m δ₀ u)) n δ t ≡ at-answers (λ ε a → each-with a (search m ε u)) n δ t
  same-eachC : (d : Maybe Bool) (n m : Nat) (δ₀ δ : Decisions) (i : ID) (l r : Tree A) (u : Tree B) → Separate (choice i l r) u → Agree (keys u) δ₀ δ
             → at-answersC (λ _ a → each-with a (search m δ₀ u)) d n δ i l r ≡ at-answersC (λ ε a → each-with a (search m ε u)) d n δ i l r
  same-each n m δ₀ δ (ret a)        u s g = cong (each-with a) (same-search m u g)
  same-each n m δ₀ δ (choice i l r) u s g = same-eachC (decided i δ) n m δ₀ δ i l r u s g
  same-each n m δ₀ δ fail           u s g = refl
  same-eachC (just false) n       m δ₀ δ i l r u s g = same-each n m δ₀ δ l u (λ j o → s j (inr (inl o))) g
  same-eachC (just true)  n       m δ₀ δ i l r u s g = same-each n m δ₀ δ r u (λ j o → s j (inr (inr o))) g
  same-eachC nothing      zero    m δ₀ δ i l r u s g = refl
  same-eachC nothing      (suc n) m δ₀ δ i l r u s g = joined
    (same-each n m δ₀ _ l u (λ j o → s j (inr (inl o))) (unseen u i false (s i (inl refl)) g))
    (same-each n m δ₀ _ r u (λ j o → s j (inr (inr o))) (unseen u i true (s i (inl refl)) g))

once-is-enough : (n m : Nat) (δ : Decisions) (t : Tree A) (u : Tree B) → Separate t u → shared-once n m δ t u ≡ again n m δ t u
once-is-enough n m δ t u s = same-each n m δ δ t u s (agree-refl (keys u) δ)

------------------------------------------------------------------------
-- The client by the verdict on the source. It needs no certificate to run, and what it gives is
-- right if the caller's environment is as it was said to be.

by-source : Bool → Nat → Nat → Decisions → Tree A → Tree B → Outcome (A × B)
by-source true  = shared-once
by-source false = again

module _ {Γ : Ctx} {e : Exp Γ (nat ⊗ nat)} {f : Envᴸ Γ → Pairᴸ} {R : _} (t : Tr Γ (nat ⊗ nat) e f R)
  (k : Nat) (rs : Regions k) (ks : Known Γ k) (γ : Envᴸ Γ) (own : Own k rs) (holds : Holds Γ k rs ks γ) (foreign : Foreign-to k rs R) where

  -- `a` and `b` are the fields of the pair that the program gives.
  client-right : (a b : Natᴸ) → f γ ≡ pairᴸ a b → (n m : Nat) (δ : Decisions)
               → by-source (split k e ks) n m δ (observeNat a) (observeNat b) ≡ again n m δ (observeNat a) (observeNat b)
  client-right a b eq n m δ = go (split k e ks) refl
    where
    first-of second-of : Pairᴸ → Natᴸ
    first-of (pairᴸ x _) = x
    first-of _           = failᴺ
    second-of (pairᴸ _ y) = y
    second-of _           = failᴺ
    fields : Parted (nat ⊗ nat) (f γ) → Separate (observeNat a) (observeNat b)
    fields (p , q , e′ , no) i x y = no i (subst (insideᴺ i) (cong first-of (trans (sym eq) e′)) (observed-key i a x)) (subst (insideᴺ i) (cong second-of (trans (sym eq) e′)) (observed-key i b y))
    go : (c : Bool) → split k e ks ≡ c → by-source c n m δ (observeNat a) (observeNat b) ≡ again n m δ (observeNat a) (observeNat b)
    go true  yes = once-is-enough n m δ (observeNat a) (observeNat b) (fields (parted t k rs ks γ own holds foreign yes))
    go false _   = refl
