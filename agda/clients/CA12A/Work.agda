{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12A, what the two searches do, counted in nodes of the tree that are looked
-- at. This is a model of a run that computes what is asked for and no more; it isn't
-- a measurement of a program. A look at the list of decisions isn't counted.
module CA12A.Work where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import CA12A.Layers

private variable
  A : Set

-- To the end of the decided choices
walk  : Decisions → Tree A → Nat
walkC : Maybe Bool → Decisions → ID → Tree A → Tree A → Nat
walk δ (ret _)        = 1
walk δ (choice i l r) = suc (walkC (decided i δ) δ i l r)
walk δ fail           = 1
walkC (just false) δ i l r = walk δ l
walkC (just true)  δ i l r = walk δ r
walkC nothing      δ i l r = 0

walks : Layer A → Nat
walks []             = 0
walks (item δ t ∷ F) = walk δ t + walks F

-- The whole result, by layers and depth first
workˡ : Nat → Layer A → Nat
workˡ f       []        = 0
workˡ zero    F@(_ ∷ _) = walks F
workˡ (suc f) F@(_ ∷ _) = walks F + workˡ f (waiting (sweep F))

workᴰ  : Nat → Decisions → Tree A → Nat
workᴰC : Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → Nat
workᴰ f δ (ret _)        = 1
workᴰ f δ (choice i l r) = suc (workᴰC (decided i δ) f δ i l r)
workᴰ f δ fail           = 1
workᴰC (just false) f       δ i l r = workᴰ f δ l
workᴰC (just true)  f       δ i l r = workᴰ f δ r
workᴰC nothing      zero    δ i l r = 0
workᴰC nothing      (suc f) δ i l r = workᴰ f ((i , false) ∷ δ) l + workᴰ f ((i , true) ∷ δ) r

------------------------------------------------------------------------
-- For the whole result both look at the same number of nodes

private
  +-zero : (m : Nat) → m + 0 ≡ m
  +-zero zero    = refl
  +-zero (suc m) = cong suc (+-zero m)

  +-suc : (m n : Nat) → m + suc n ≡ suc (m + n)
  +-suc zero    n = refl
  +-suc (suc m) n = cong suc (+-suc m n)

  +-comm : (m n : Nat) → m + n ≡ n + m
  +-comm zero    n = sym (+-zero n)
  +-comm (suc m) n = trans (cong suc (+-comm m n)) (sym (+-suc n m))

  +-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  +-assoc zero    b c = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)

  exchange : (a b c d : Nat) → (a + b) + (c + d) ≡ (a + c) + (b + d)
  exchange a b c d = trans (+-assoc a b (c + d)) (trans (cong (a +_)
    (trans (sym (+-assoc b c d)) (trans (cong (_+ d) (+-comm b c)) (+-assoc c b d)))) (sym (+-assoc a c (b + d))))

  stage-work : Nat → Stage A → Nat
  stage-work f       (answer _)       = 0
  stage-work f       dead             = 0
  stage-work zero    (opened _ _ _ _) = 0
  stage-work (suc f) (opened δ i l r) = workᴰ f ((i , false) ∷ δ) l + workᴰ f ((i , true) ∷ δ) r

  settled-work  : (f : Nat) (δ : Decisions) (t : Tree A) → workᴰ f δ t ≡ walk δ t + stage-work f (settle δ t)
  settled-workC : (d : Maybe Bool) (f : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → workᴰC d f δ i l r ≡ walkC d δ i l r + stage-work f (settleC d δ i l r)
  settled-work f δ (ret _)        = refl
  settled-work f δ (choice i l r) = cong suc (settled-workC (decided i δ) f δ i l r)
  settled-work f δ fail           = refl
  settled-workC (just false) f       δ i l r = settled-work f δ l
  settled-workC (just true)  f       δ i l r = settled-work f δ r
  settled-workC nothing      zero    δ i l r = refl
  settled-workC nothing      (suc f) δ i l r = refl

  each-work : Nat → Layer A → Nat
  each-work f []             = 0
  each-work f (item δ t ∷ F) = workᴰ f δ t + each-work f F

  no-fuel : (F : Layer A) → each-work 0 F ≡ walks F
  no-fuel []             = refl
  no-fuel (item δ t ∷ F) = trans (cong (_+ each-work 0 F) (trans (settled-work 0 δ t) (trans (cong (walk δ t +_) (nothing-more (settle δ t))) (+-zero _))))
                             (cong (walk δ t +_) (no-fuel F))
    where
    nothing-more : (s : Stage _) → stage-work 0 s ≡ 0
    nothing-more (answer _)       = refl
    nothing-more dead             = refl
    nothing-more (opened _ _ _ _) = refl

  one-more : (f : Nat) (F : Layer A) → each-work (suc f) F ≡ walks F + each-work f (waiting (sweep F))
  one-more f []             = refl
  one-more f (item δ t ∷ F) = trans (cong (_+ each-work (suc f) F) (settled-work (suc f) δ t))
    (trans (cong (walk δ t + stage-work (suc f) (settle δ t) +_) (one-more f F))
      (trans (exchange (walk δ t) (stage-work (suc f) (settle δ t)) (walks F) _) (cong (walk δ t + walks F +_) (sent (settle δ t)))))
    where
    sent : (s : Stage _) → stage-work (suc f) s + each-work f (waiting (sweep F)) ≡ each-work f (waiting (staged s ⟫ sweep F))
    sent (answer _)       = refl
    sent dead             = refl
    sent (opened ε i l r) = +-assoc (workᴰ f _ l) (workᴰ f _ r) _

  by-layers : (f : Nat) (F : Layer A) → workˡ f F ≡ each-work f F
  by-layers f       []        = refl
  by-layers zero    G@(_ ∷ _) = sym (no-fuel G)
  by-layers (suc f) G@(_ ∷ _) = trans (cong (walks G +_) (by-layers f (waiting (sweep G)))) (sym (one-more f G))

same-work : (f : Nat) (δ : Decisions) (t : Tree A) → workˡ f (start δ t) ≡ workᴰ f δ t
same-work f δ t = trans (by-layers f (start δ t)) (+-zero (workᴰ f δ t))

------------------------------------------------------------------------
-- Up to the first answer: whether there is one, and the nodes looked at until then

Look : Set
Look = Bool × Nat

after : Nat → Look → Look
after n (b , m) = b , n + m

-- The second is looked at only if the first ends without an answer.
_then_ : Look → Look → Look
(true  , m) then _ = true , m
(false , m) then l = after m l

stops : Stage A → Bool
stops (answer _) = true
stops _          = false

sweep-first : Layer A → Look
sweep-first []             = false , 0
sweep-first (item δ t ∷ F) = (stops (settle δ t) , walk δ t) then sweep-first F

firstˡ : Nat → Layer A → Look
firstˡ f       []        = false , 0
firstˡ zero    F@(_ ∷ _) = sweep-first F
firstˡ (suc f) F@(_ ∷ _) = sweep-first F then firstˡ f (waiting (sweep F))

firstᴰ  : Nat → Decisions → Tree A → Look
firstᴰC : Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → Look
firstᴰ f δ (ret _)        = true , 1
firstᴰ f δ (choice i l r) = after 1 (firstᴰC (decided i δ) f δ i l r)
firstᴰ f δ fail           = false , 1
firstᴰC (just false) f       δ i l r = firstᴰ f δ l
firstᴰC (just true)  f       δ i l r = firstᴰ f δ r
firstᴰC nothing      zero    δ i l r = false , 0
firstᴰC nothing      (suc f) δ i l r = firstᴰ f ((i , false) ∷ δ) l then firstᴰ f ((i , true) ∷ δ) r

------------------------------------------------------------------------
-- The greatest number of subtrees in one layer, with the layer that is left at the end

size : {B : Set} → List B → Nat
size []       = 0
size (_ ∷ xs) = suc (size xs)

widest : Nat → Layer A → Nat
widest f       []        = 0
widest zero    F@(_ ∷ _) = max (size F) (size (waiting (sweep F)))
widest (suc f) F@(_ ∷ _) = max (size F) (widest f (waiting (sweep F)))

-- A layer has at most twice the subtrees of the one before.
doubles : (F : Layer A) → size (waiting (sweep F)) ≤ size F + size F
doubles []             = tt
doubles (item δ t ∷ F) = subst (size (waiting (staged (settle δ t) ⟫ sweep F)) ≤_) (sym (cong suc (+-suc (size F) (size F)))) (go (settle δ t))
  where
  go : (s : Stage _) → size (waiting (staged s ⟫ sweep F)) ≤ suc (suc (size F + size F))
  go (answer _)       = ≤-suc (size (waiting (sweep F))) (suc (size F + size F)) (≤-suc (size (waiting (sweep F))) (size F + size F) (doubles F))
  go dead             = ≤-suc (size (waiting (sweep F))) (suc (size F + size F)) (≤-suc (size (waiting (sweep F))) (size F + size F) (doubles F))
  go (opened _ _ _ _) = doubles F
