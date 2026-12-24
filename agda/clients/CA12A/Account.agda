{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12A: no occurrence is lost, made or repeated. At every budget the
-- derivations are split into those behind the returned positions and those still
-- behind the waiting subtrees, one to one, and the price says which.
module CA12A.Account where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA11E.Price using (price)
open import CA12A.Layers

private variable
  A : Set
  v : A

-- The derivations behind a layer, and what they cost from here on
Behind : Layer A → A → Set
Behind []             v = ⊥
Behind (item δ t ∷ F) v = Derivation δ t v ⊎ Behind F v

cost : (F : Layer A) → Behind F v → Nat
cost (item δ t ∷ F) (inl d) = price δ t d
cost (item δ t ∷ F) (inr b) = cost F b

⊎-unitʳ : {B : Set} → B ⊎ ⊥ ≅ B
⊎-unitʳ = iso (λ { (inl b) → b ; (inr ()) }) inl (λ { (inl b) → refl ; (inr ()) }) (λ _ → refl)

⊎-assoc : {B C D : Set} → (B ⊎ C) ⊎ D ≅ B ⊎ (C ⊎ D)
⊎-assoc = iso
  (λ { (inl (inl b)) → inl b ; (inl (inr c)) → inr (inl c) ; (inr d) → inr (inr d) })
  (λ { (inl b) → inl (inl b) ; (inr (inl c)) → inl (inr c) ; (inr (inr d)) → inr d })
  (λ { (inl (inl b)) → refl ; (inl (inr c)) → refl ; (inr d) → refl })
  (λ { (inl b) → refl ; (inr (inl c)) → refl ; (inr (inr d)) → refl })

------------------------------------------------------------------------
-- Following the decided choices

StageD : Stage A → A → Set
StageD (answer w)       v = w ≡ v
StageD dead             v = ⊥
StageD (opened δ i l r) v = DerivationC nothing δ i l r v

settled  : (δ : Decisions) (t : Tree A) → StageD (settle δ t) v ≅ Derivation δ t v
settledC : (d : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) → StageD (settleC d δ i l r) v ≅ DerivationC d δ i l r v
settled δ (ret w)        = id≅
settled δ (choice i l r) = settledC (decided i δ) δ i l r
settled δ fail           = id≅
settledC (just false) δ i l r = settled δ l
settledC (just true)  δ i l r = settled δ r
settledC nothing      δ i l r = id≅

stage-cost : (s : Stage A) → StageD s v → Nat
stage-cost (answer w)       _       = zero
stage-cost (opened δ i l r) (inl a) = suc (price ((i , false) ∷ δ) l a)
stage-cost (opened δ i l r) (inr b) = suc (price ((i , true) ∷ δ) r b)

settled-cost  : (δ : Decisions) (t : Tree A) (d : StageD (settle δ t) v) → price δ t (to (settled δ t) d) ≡ stage-cost (settle δ t) d
settled-costC : (c : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) (d : StageD (settleC c δ i l r) v)
              → CA11E.Price.priceC c δ i l r (to (settledC c δ i l r) d) ≡ stage-cost (settleC c δ i l r) d
settled-cost δ (ret w)        d = refl
settled-cost δ (choice i l r) d = settled-costC (decided i δ) δ i l r d
settled-costC (just false) δ i l r d       = settled-cost δ l d
settled-costC (just true)  δ i l r d       = settled-cost δ r d
settled-costC nothing      δ i l r (inl a) = refl
settled-costC nothing      δ i l r (inr b) = refl

------------------------------------------------------------------------
-- One layer: every derivation behind it is behind a returned position, or behind the next layer

Split : State A → A → Set
Split s v = (v ∈ found s) ⊎ Behind (waiting s) v

joined : (s : Stage A) (r : State A) → Split (staged s ⟫ r) v ≅ StageD s v ⊎ Split r v
joined (answer w) r = ⊎-assoc
joined dead       r = iso inr (λ { (inr x) → x ; (inl ()) }) (λ _ → refl) (λ { (inr x) → refl ; (inl ()) })
joined (opened δ i l r) s = iso
  (λ { (inl x) → inr (inl x) ; (inr (inl a)) → inl (inl a) ; (inr (inr (inl b))) → inl (inr b) ; (inr (inr (inr c))) → inr (inr c) })
  (λ { (inl (inl a)) → inr (inl a) ; (inl (inr b)) → inr (inr (inl b)) ; (inr (inl x)) → inl x ; (inr (inr c)) → inr (inr (inr c)) })
  (λ { (inl x) → refl ; (inr (inl a)) → refl ; (inr (inr (inl b))) → refl ; (inr (inr (inr c))) → refl })
  (λ { (inl (inl a)) → refl ; (inl (inr b)) → refl ; (inr (inl x)) → refl ; (inr (inr c)) → refl })

swept : (F : Layer A) → Split (sweep F) v ≅ Behind F v
swept []             = ⊎-unitʳ
swept (item δ t ∷ F) = joined (settle δ t) (sweep F) ∘≅ (settled δ t ⊎≅ swept F)

-- What a layer returns is free from there, and what it sends on costs one more than it will cost there.
swept-found : (F : Layer A) (x : v ∈ found (sweep F)) → cost F (to (swept F) (inl x)) ≡ zero
swept-found (item δ t ∷ F) x = go (settle δ t) (settled δ t) (settled-cost δ t) x
  where
  go : (s : Stage _) (h : StageD s _ ≅ Derivation δ t _) → ((d : StageD s _) → price δ t (to h d) ≡ stage-cost s d)
     → (x : _ ∈ found (staged s ⟫ sweep F)) → cost (item δ t ∷ F) (to (joined s (sweep F) ∘≅ (h ⊎≅ swept F)) (inl x)) ≡ zero
  go (answer w)       h c (inl e) = c e
  go (answer w)       h c (inr x) = swept-found F x
  go dead             h c x       = swept-found F x
  go (opened _ _ _ _) h c x       = swept-found F x

swept-waiting : (F : Layer A) (b : Behind (waiting (sweep F)) v) → cost F (to (swept F) (inr b)) ≡ suc (cost (waiting (sweep F)) b)
swept-waiting (item δ t ∷ F) b = go (settle δ t) (settled δ t) (settled-cost δ t) b
  where
  go : (s : Stage _) (h : StageD s _ ≅ Derivation δ t _) → ((d : StageD s _) → price δ t (to h d) ≡ stage-cost s d)
     → (b : Behind (waiting (staged s ⟫ sweep F)) _)
     → cost (item δ t ∷ F) (to (joined s (sweep F) ∘≅ (h ⊎≅ swept F)) (inr b)) ≡ suc (cost (waiting (staged s ⟫ sweep F)) b)
  go (answer w)       h c b             = swept-waiting F b
  go dead             h c b             = swept-waiting F b
  go (opened _ _ _ _) h c (inl a)       = c (inl a)
  go (opened _ _ _ _) h c (inr (inl a)) = c (inr a)
  go (opened _ _ _ _) h c (inr (inr b)) = swept-waiting F b

------------------------------------------------------------------------
-- Up to any budget

accounted : (f : Nat) (F : Layer A) → Split (layers f F) v ≅ Behind F v
accounted f       []      = ⊎-unitʳ
accounted zero    (p ∷ F) = swept (p ∷ F)
accounted (suc f) (p ∷ F) = (∈-++ (found s) ⊎≅ id≅) ∘≅ ⊎-assoc ∘≅ (id≅ ⊎≅ accounted f (waiting s)) ∘≅ swept (p ∷ F)
  where s = sweep (p ∷ F)

-- What is returned costs at most the budget, and what waits costs more.
within : (f : Nat) (F : Layer A) (x : v ∈ found (layers f F)) → cost F (to (accounted f F) (inl x)) ≤ f
within zero    (p ∷ F) x = subst (_≤ zero) (sym (swept-found (p ∷ F) x)) tt
within (suc f) (p ∷ F) x with ∈-++⁻ (found (sweep (p ∷ F))) x
... | inl y = subst (_≤ suc f) (sym (swept-found (p ∷ F) y)) tt
... | inr y = subst (_≤ suc f) (sym (swept-waiting (p ∷ F) (to (accounted f (waiting (sweep (p ∷ F)))) (inl y))))
                (within f (waiting (sweep (p ∷ F))) y)

beyond : (f : Nat) (F : Layer A) (b : Behind (waiting (layers f F)) v) → cost F (to (accounted f F) (inr b)) ≡ suc f + cost (waiting (layers f F)) b
beyond zero    (p ∷ F) b = swept-waiting (p ∷ F) b
beyond (suc f) (p ∷ F) b = trans (swept-waiting (p ∷ F) _) (cong suc (beyond f (waiting (sweep (p ∷ F))) b))
