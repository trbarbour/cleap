{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20C, what the partition says of a plan's search: for enough fuel the satisfying
-- assignments are the answers' occurrences with their completions; at any fuel every
-- assignment succeeds, fails or is stopped.
module CA20C.Match where

open import Kics.Base
open import Kics.Bag using (_≅_ ; iso ; to ; from ; from-to ; to-from ; id≅ ; _∘≅_ ; Σ≅ ; ×≅ ; sym ; trans ; cong ; subst)
open import Kics.Runtime
open import CA14C.Program
open import CA18D.Word
open import CA18D.Paths using (Consistent-unique)
open import CA19B.Plan
open import CA20C.Ends
open import CA20C.Assign
open import CA20C.Partition

private variable
  A B C : Set

private
  along : {x y : Maybe A} {v : A} → x ≡ y → Yields x v ≅ Yields y v
  along refl = id≅

  -- A change of the first component, when nothing can be told of the second.
  over : {P : C → Set} → ((c : C) (p q : P c) → p ≡ q) → (h : B ≅ C) → Σ C P ≅ Σ B (λ b → P (to h b))
  over {C = C} {B = B} {P = P} one h = iso (λ { (c , p) → from h c , subst P (sym (to-from h c)) p }) (λ { (b , p) → to h b , p })
    (λ { (c , p) → pair P one (to-from h c) }) (λ { (b , p) → pair (λ b → P (to h b)) (λ b → one (to h b)) (from-to h b) })
    where
    pair : {X : Set} (Q : X → Set) → ((x : X) (p q : Q x) → p ≡ q) → {x y : X} {p : Q x} {q : Q y} → x ≡ y → (x , p) ≡ (y , q)
    pair Q one {x} {p = p} {q} refl = cong (x ,_) (one x p q)

module _ (m : Nat) (ws : Keys m) (δ : Decisions) (p : Plan A) (asks : Asks-only m ws δ p) where

  private
    cover = covers m ws δ p asks
    α : Bits m → ID → Bool
    α = assigned m ws δ

  -- An end that doesn't halt has the result of each assignment that completes it, at any fuel.
  settled : (f : Nat) (ρ : Bits m) (e : End A) → e ∈ ends f δ (tree p) → Completes m ws δ (fst e) ρ → Goes-on (snd e) → result-under (α ρ) p ≡ outcome-of (snd e)
  settled f ρ e q c g = trans (sym (runs-tree (α ρ) p)) (trans (fate-result (α ρ) f δ (tree p) (assigned-respects m ws δ ρ consistent-ρ) (subst (λ e → Goes-on (snd e)) it g)) (cong (λ e → outcome-of (snd e)) (sym it)))
    where
    it = own m ws ρ δ f δ (tree p) cover e q c
    consistent-ρ = from (place m ws ρ f δ (tree p) cover) (e , q , c)

  ----------------------------------------------------------------------
  -- 2. Enough fuel: no search, tree or fuel on the left; the unchanged search on the right

  Satisfying : A → Bits m → Set
  Satisfying v ρ = Consistent m δ ws ρ × Yields (result-under (α ρ) p) v

  satisfying≅occurrences : (f : Nat) → Exhausted (status (search f δ (tree p))) → (v : A) (ρ : Bits m)
                         → Satisfying v ρ ≅ Σ (v ∈ answers (search f δ (tree p))) λ q → Completes m ws δ (path-of f δ (tree p) q) ρ
  satisfying≅occurrences f x v ρ = ×≅ (place m ws ρ f δ (tree p) cover) id≅
    ∘≅ iso {B = Σ (End A) λ e → ((e ∈ es) × Completes m ws δ (fst e) ρ) × Yields (result-under (α ρ) p) v}
           (λ { ((e , q , c) , y) → e , (q , c) , y }) (λ { (e , (q , c) , y) → (e , q , c) , y }) (λ _ → refl) (λ _ → refl)
    ∘≅ Σ≅ (λ e → Σ≅ λ { (q , c) → along (settled f ρ e q c (no-halt es done q)) })
    ∘≅ iso {B = Σ (Successful es v) λ s → Completes m ws δ (fst (fst s)) ρ}
           (λ { (e , (q , c) , y) → (e , q , y) , c }) (λ { ((e , q , y) , c) → e , (q , c) , y }) (λ _ → refl) (λ _ → refl)
    ∘≅ over (λ s → Consistent-unique m _ ws ρ) (occurrences f δ (tree p))
    where
    es = ends f δ (tree p)
    done : Exhausted (ends-status es)
    done = subst (λ o → Exhausted (status o)) (searched f δ (tree p)) x

  -- The same with the derivations of the tree
  satisfying≅derivations : (f : Nat) (x : Exhausted (status (search f δ (tree p)))) → (v : A) (ρ : Bits m)
                         → Satisfying v ρ ≅ Σ (Derivation δ (tree p) v) λ d → Completes m ws δ (path-of f δ (tree p) (from (exact f δ (tree p) x) d)) ρ
  satisfying≅derivations f x v ρ = satisfying≅occurrences f x v ρ ∘≅ over (λ q → Consistent-unique m _ ws ρ) (back (exact f δ (tree p) x))
    where
    back : {X Y : Set} → X ≅ Y → Y ≅ X
    back h = iso (from h) (to h) (to-from h) (from-to h)

  ----------------------------------------------------------------------
  -- 3. Any fuel: three classes, and nothing is in two of them

  Is-won Is-lost Is-halted : Kind A → Set
  Is-won (won _) = ⊤
  Is-won lost    = ⊥
  Is-won halted  = ⊥
  Is-lost (won _) = ⊥
  Is-lost lost    = ⊤
  Is-lost halted  = ⊥
  Is-halted (won _) = ⊥
  Is-halted lost    = ⊥
  Is-halted halted  = ⊤

  In-class : (Kind A → Set) → Nat → Bits m → Set
  In-class K f ρ = Σ (End A) λ e → ((e ∈ ends f δ (tree p)) × Completes m ws δ (fst e) ρ) × K (snd e)

  Succeeds Fails Stopped : Nat → Bits m → Set
  Succeeds = In-class Is-won
  Fails    = In-class Is-lost
  Stopped  = In-class Is-halted

  partition : (f : Nat) (ρ : Bits m) → Consistent m δ ws ρ ≅ Succeeds f ρ ⊎ Fails f ρ ⊎ Stopped f ρ
  partition f ρ = place m ws ρ f δ (tree p) cover ∘≅ iso
    (λ { (e , q) → sorted e (snd e) (λ g → g) q }) (λ { (inl (e , q , _)) → e , q ; (inr (inl (e , q , _))) → e , q ; (inr (inr (e , q , _))) → e , q })
    (λ { ((r , won _) , q) → refl ; ((r , lost) , q) → refl ; ((r , halted) , q) → refl })
    (λ { (inl ((r , won _) , q , _)) → refl ; (inr (inl ((r , lost) , q , _))) → refl ; (inr (inr ((r , halted) , q , _))) → refl })
    where
    sorted : (e : End A) (k : Kind A) → ({K : Kind A → Set} → K k → K (snd e)) → (e ∈ ends f δ (tree p)) × Completes m ws δ (fst e) ρ → Succeeds f ρ ⊎ Fails f ρ ⊎ Stopped f ρ
    sorted e (won _) g q = inl (e , q , g {Is-won} tt)
    sorted e lost    g q = inr (inl (e , q , g {Is-lost} tt))
    sorted e halted  g q = inr (inr (e , q , g {Is-halted} tt))

  -- The first two classes have the final result already.
  won-result : (f : Nat) (ρ : Bits m) → Succeeds f ρ → Σ A λ v → result-under (α ρ) p ≡ just v
  won-result f ρ ((r , won v) , (q , c) , _) = v , settled f ρ (r , won v) q c tt

  lost-result : (f : Nat) (ρ : Bits m) → Fails f ρ → result-under (α ρ) p ≡ nothing
  lost-result f ρ ((r , lost) , (q , c) , _) = settled f ρ (r , lost) q c tt

  -- The third is empty when the search is exhausted.
  none-stopped : (f : Nat) → Exhausted (status (search f δ (tree p))) → (ρ : Bits m) → Stopped f ρ → ⊥
  none-stopped f x ρ ((r , halted) , (q , _) , _) = no-halt (ends f δ (tree p)) (subst (λ o → Exhausted (status o)) (searched f δ (tree p)) x) q

------------------------------------------------------------------------
-- Which assignments are stopped: those whose own path has more open draws than the fuel.
-- Nobody has to run the search for that.

price  : (ID → Bool) → Decisions → Tree A → Nat
priceC : (ID → Bool) → Maybe Bool → Decisions → ID → Tree A → Tree A → Nat
price α δ (ret _)        = 0
price α δ fail           = 0
price α δ (choice i l r) = priceC α (decided i δ) δ i l r
priceC α (just false) δ i l r = price α δ l
priceC α (just true)  δ i l r = price α δ r
priceC α nothing      δ i l r = suc (side (α i) (price α ((i , false) ∷ δ) l) (price α ((i , true) ∷ δ) r))

halts : Kind A → Bool
halts (won _) = false
halts lost    = false
halts halted  = true

above : Nat → Nat → Bool
above zero    f       = false
above (suc c) zero    = true
above (suc c) (suc f) = above c f

fate-halts  : (α : ID → Bool) (f : Nat) (δ : Decisions) (t : Tree A) → halts (snd (fate α f δ t)) ≡ above (price α δ t) f
fate-haltsC : (α : ID → Bool) (c : Maybe Bool) (f : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → halts (snd (fateC α c f δ i l r)) ≡ above (priceC α c δ i l r) f
fate-halts α f δ (ret _)        = refl
fate-halts α f δ fail           = refl
fate-halts α f δ (choice i l r) = fate-haltsC α (decided i δ) f δ i l r
fate-haltsC α (just false) f       δ i l r = fate-halts α f δ l
fate-haltsC α (just true)  f       δ i l r = fate-halts α f δ r
fate-haltsC α nothing      zero    δ i l r = refl
fate-haltsC α nothing      (suc f) δ i l r = go (α i)
  where
  go : (b : Bool) → halts (snd (side b (fate α f ((i , false) ∷ δ) l) (fate α f ((i , true) ∷ δ) r))) ≡ above (side b (price α ((i , false) ∷ δ) l) (price α ((i , true) ∷ δ) r)) f
  go false = fate-halts α f _ l
  go true  = fate-halts α f _ r

-- In terms of the search's ends, for each assignment
stopped-by-price : (m : Nat) (ws : Keys m) (δ : Decisions) (p : Plan A) → Asks-only m ws δ p → (f : Nat) (ρ : Bits m) (e : End A) → e ∈ ends f δ (tree p) → Completes m ws δ (fst e) ρ
                 → halts (snd e) ≡ above (price (assigned m ws δ ρ) δ (tree p)) f
stopped-by-price m ws δ p h f ρ e q c = trans (cong (λ e → halts (snd e)) (own m ws ρ δ f δ (tree p) (covers m ws δ p h) e q c)) (fate-halts (assigned m ws δ ρ) f δ (tree p))
