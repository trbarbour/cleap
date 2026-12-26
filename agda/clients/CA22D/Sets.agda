{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22D, the sets. An item's set is all assignments that agree with its decisions. It is
-- divided among the halted ends that the item stands for. And an assignment halts in the search
-- exactly if it is in the set of a waiting item, and then it is in one only.
module CA22D.Sets where

open import Kics.Base
open import Kics.Bag using (_≅_ ; iso ; to ; from ; from-to ; to-from ; id≅ ; _∘≅_ ; _⊎≅_ ; each ; unique ; sym ; trans ; cong ; subst)
open import Kics.Runtime
open import CA14C.Program
open import CA15B.Regions using (_≟ᵇ_)
open import CA18D.Word using (need ; Consistent)
open import CA18D.Paths using (Consistent-unique)
open import CA19B.Plan
open import CA19B.Table using (follow)
open import CA20C.Assign
open import CA20C.Ends
open import CA20C.Match using (halts)
open import CA20C.Partition
open import CA20D.Account
open import CA20D.Flat using (is-left)
open import CA20D.InPlace using (each-++)
open import CA22D.Stands
open import CA22D.Priced
open import CA22D.Grouped

private variable
  A B : Set

private
  inverse : A ≅ B → B ≅ A
  inverse f = iso (from f) (to f) (to-from f) (from-to f)

  -- Two statements with at most one proof each
  both-ways : {P Q : Set} → ((p q : P) → p ≡ q) → ((p q : Q) → p ≡ q) → (P → Q) → (Q → P) → P ≅ Q
  both-ways u v f g = iso f g (λ p → u _ p) (λ q → v _ q)

  pair≡ : {P Q : Set} {p p′ : P} {q q′ : Q} → p ≡ p′ → q ≡ q′ → (p , q) ≡ (p′ , q′)
  pair≡ refl refl = refl

  Some-of : (B → Set) → List B → Set
  Some-of {B} P xs = Σ B λ x → (x ∈ xs) × P x

  no-member : (P : B → Set) → Some-of P [] ≅ ⊥
  no-member P = iso (λ { (_ , () , _) }) (λ ()) (λ { (_ , () , _) }) (λ ())

  first-or : (P : B → Set) (x : B) (xs : List B) → Some-of P (x ∷ xs) ≅ (P x ⊎ Some-of P xs)
  first-or P x xs = iso (λ { (_ , inl refl , p) → inl p ; (y , inr i , p) → inr (y , i , p) }) (λ { (inl p) → x , inl refl , p ; (inr (y , i , p)) → y , inr i , p })
    (λ { (_ , inl refl , p) → refl ; (y , inr i , p) → refl }) (λ { (inl p) → refl ; (inr _) → refl })

  alone : (P : B → Set) (x : B) → P x ≅ Some-of P (x ∷ [])
  alone P x = iso (λ p → x , inl refl , p) (λ { (_ , inl refl , p) → p }) (λ _ → refl) (λ { (_ , inl refl , p) → refl })

  in-two : (P : B → Set) (xs ys : List B) → Some-of P (xs ++ ys) ≅ (Some-of P xs ⊎ Some-of P ys)
  in-two P []       ys = iso inr (λ { (inl (_ , () , _)) ; (inr s) → s }) (λ _ → refl) (λ { (inl (_ , () , _)) ; (inr _) → refl })
  in-two P (x ∷ xs) ys = first-or P x (xs ++ ys) ∘≅ (id≅ ⊎≅ in-two P xs ys) ∘≅ iso
    (λ { (inl p) → inl (inl p) ; (inr (inl s)) → inl (inr s) ; (inr (inr t)) → inr t }) (λ { (inl (inl p)) → inl p ; (inl (inr s)) → inr (inl s) ; (inr t) → inr (inr t) })
    (λ { (inl p) → refl ; (inr (inl s)) → refl ; (inr (inr t)) → refl }) (λ { (inl (inl p)) → refl ; (inl (inr s)) → refl ; (inr t) → refl }) ∘≅ (inverse (first-or P x xs) ⊎≅ id≅)

  same-list : (P : B → Set) {xs ys : List B} → xs ≡ ys → Some-of P xs ≅ Some-of P ys
  same-list P refl = id≅

-- The set of an item, for a word of keys that the caller chooses
In-set : (m : Nat) → Keys m → Bits m → Held A → Set
In-set m ws ρ h = Consistent m (decisions h) ws ρ

------------------------------------------------------------------------
-- 1. The set of one item, divided among its halted ends

module _ {A : Set} (m : Nat) (ws : Keys m) (ρ : Bits m) where

  private
    under-same : {δ δ′ : Decisions} → δ ≡ δ′ → Consistent m δ ws ρ ≅ Consistent m δ′ ws ρ
    under-same refl = id≅

    follow-++ : (δ : Decisions) (r r′ : Route) → follow δ (r ++ r′) ≡ follow (follow δ r) r′
    follow-++ δ []      r′ = refl
    follow-++ δ (d ∷ r) r′ = follow-++ (d ∷ δ) r r′

    -- All ends are halted, so nothing is lost with the kinds.
    by-routes : (δ δ₀ : Decisions) (pre : Route) → δ ≡ follow δ₀ pre → (es : List (End A)) → All-halted es
              → Completed m ws δ es ρ ≅ Some-of (λ r → Completes m ws δ₀ r ρ) (map (pre ++_) (halted-routes es))
    by-routes δ δ₀ pre s []                  _        = no-member _ ∘≅ inverse (no-member _)
    by-routes δ δ₀ pre s ((r , won _) ∷ es)  (() , _)
    by-routes δ δ₀ pre s ((r , lost) ∷ es)   (() , _)
    by-routes δ δ₀ pre s ((r , halted) ∷ es) (_ , h)  = first-or _ (r , halted) es
      ∘≅ (under-same (trans (cong (λ δ → follow δ r) s) (sym (follow-++ δ₀ pre r))) ⊎≅ by-routes δ δ₀ pre s es h) ∘≅ inverse (first-or _ (pre ++ r) _)

  one-item : (δ₀ : Decisions) (h : Held A) → Whole δ₀ h → Covers m ws (decisions h) (tree (plan-of (work h)))
           → In-set m ws ρ h ≅ Some-of (λ r → Completes m ws δ₀ r ρ) (stands-for δ₀ h)
  one-item δ₀ h (s , a , _) c = place m ws ρ (paid-in h) (decisions h) (tree (plan-of (work h))) c ∘≅ by-routes (decisions h) δ₀ (drop-preset δ₀ (position h)) s _ a

------------------------------------------------------------------------
-- 2. All items. `δ₀` are the decisions before the run, which `assigned` needs.

  module _ (δ₀ : Decisions) where

    α : ID → Bool
    α = assigned m ws δ₀ ρ

    Halts : End A → Set
    Halts e = halts (snd e) ≡ true

    -- The word covers the plan of each waiting item.
    covered-from : (p : Plan A) (f : Nat) (δ : Decisions) (π : Route) → Covers m ws δ (tree p) → (h : Held A) → h ∈ waiting (account f δ π p) → Covers m ws (decisions h) (tree (plan-of (work h)))
    covered-from (block n ks gs g) f δ π c = go (left-to-pay (need n δ ks) f)
      where
      go : (o : Maybe Nat) → (h : Held A) → h ∈ waiting (settle o δ π n ks gs g) → Covers m ws (decisions h) (tree (plan-of (work h)))
      go nothing  h ()
      go (just _) h (inl e) = subst (λ h → Covers m ws (decisions h) (tree (plan-of (work h)))) e c
      go (just _) h (inr ())
    covered-from (split i p q) f δ π c = go (decided i δ) refl f c
      where
      go : (o : Maybe Bool) → decided i δ ≡ o → (f : Nat) → CoversC o m ws δ i (tree p) (tree q) → (h : Held A) → h ∈ waiting (accountC o f δ π i p q) → Covers m ws (decisions h) (tree (plan-of (work h)))
      go (just false) u f       c h k           = covered-from p f δ _ c h k
      go (just true)  u f       c h k           = covered-from q f δ _ c h k
      go nothing      u zero    c h (inl e)     = subst (λ h → Covers m ws (decisions h) (tree (plan-of (work h)))) e (subst (λ o → CoversC o m ws δ i (tree p) (tree q)) (sym u) c)
      go nothing      u zero    c h (inr ())
      go nothing      u (suc f) (_ , c , d) h k = by (∈-++⁻ (waiting (account f _ _ p)) (subst (h ∈_) (each-++ (account f _ _ p) _ waiting-in) k))
        where
        by : (h ∈ waiting (account f ((i , false) ∷ δ) (π ▹ (i , false)) p)) ⊎ (h ∈ waiting (account f ((i , true) ∷ δ) (π ▹ (i , true)) q)) → Covers m ws (decisions h) (tree (plan-of (work h)))
        by (inl k) = covered-from p f _ _ c h k
        by (inr k) = covered-from q f _ _ d h k

    private
      halts-once : {b : Bool} (p q : b ≡ true) → p ≡ q
      halts-once p q = unique _≟ᵇ_ p q

      Stops : Nat → Decisions → Tree A → Set
      Stops f δ t = Consistent m δ ws ρ × Halts (fate α f δ t)

      stops-once : (f : Nat) (δ : Decisions) (t : Tree A) (s s′ : Stops f δ t) → s ≡ s′
      stops-once f δ t (c , h) (d , k) = pair≡ (Consistent-unique m δ ws ρ c d) (halts-once h k)

      none-here : {X : Set} → (X → ⊥) → X ≅ ⊥
      none-here n = iso n (λ ()) (λ x → ⊥-elim (n x)) (λ ())

      off : {P : Set} → false ≡ true → P
      off ()

    -- An open split with a unit: the row takes the one side that has its bit.
    either-side : (f : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → decided i δ ≡ nothing → Named m ws i
                → (Consistent m δ ws ρ × Halts (fateC α nothing (suc f) δ i l r)) ≅ (Stops f ((i , false) ∷ δ) l ⊎ Stops f ((i , true) ∷ δ) r)
    either-side f δ i l r u n = both-ways (λ { (c , h) (d , k) → pair≡ (Consistent-unique m δ ws ρ c d) (halts-once h k) }) once there back
      where
      F = divided m δ ws ρ i u n
      side-of : Bool → End A
      side-of b = side b (fate α f ((i , false) ∷ δ) l) (fate α f ((i , true) ∷ δ) r)
      bit-is : (b : Bool) → Consistent m ((i , b) ∷ δ) ws ρ → α i ≡ b
      bit-is b d = let n′ , e = assigned-named m ws δ₀ ρ i n in trans e (drawn-bit m δ ws ρ i b d n′)
      there : Consistent m δ ws ρ × Halts (fateC α nothing (suc f) δ i l r) → Stops f ((i , false) ∷ δ) l ⊎ Stops f ((i , true) ∷ δ) r
      there (c , h) = by (to F c)
        where
        by : Consistent m ((i , false) ∷ δ) ws ρ ⊎ Consistent m ((i , true) ∷ δ) ws ρ → Stops f ((i , false) ∷ δ) l ⊎ Stops f ((i , true) ∷ δ) r
        by (inl d) = inl (d , subst (λ b → Halts (side-of b)) (bit-is false d) h)
        by (inr d) = inr (d , subst (λ b → Halts (side-of b)) (bit-is true d) h)
      back : Stops f ((i , false) ∷ δ) l ⊎ Stops f ((i , true) ∷ δ) r → Consistent m δ ws ρ × Halts (fateC α nothing (suc f) δ i l r)
      back (inl (d , h)) = from F (inl d) , subst (λ b → Halts (side-of b)) (sym (bit-is false d)) h
      back (inr (d , h)) = from F (inr d) , subst (λ b → Halts (side-of b)) (sym (bit-is true d)) h
      once : (s t : Stops f ((i , false) ∷ δ) l ⊎ Stops f ((i , true) ∷ δ) r) → s ≡ t
      once (inl s)       (inl t)       = cong inl (stops-once f _ l s t)
      once (inr s)       (inr t)       = cong inr (stops-once f _ r s t)
      once (inl (d , _)) (inr (e , _)) = off (trans (sym (bit-is false d)) (bit-is true e))
      once (inr (d , _)) (inl (e , _)) = off (trans (sym (bit-is false e)) (bit-is true d))

    in-one-from : (p : Plan A) (f : Nat) (δ : Decisions) (π : Route) → Covers m ws δ (tree p) → Stops f δ (tree p) ≅ Some-of (In-set m ws ρ) (waiting (account f δ π p))
    in-one-from (block n ks gs g) f δ π c = go (left-to-pay (need n δ ks) f) (fate-priced α (need n δ ks) f δ (tree (block n ks gs g)) (block-price n ks gs g δ))
      where
      t = tree (block n ks gs g)
      go : (o : Maybe Nat) → halts (snd (fate α f δ t)) ≡ is-left o → Stops f δ t ≅ Some-of (In-set m ws ρ) (waiting (settle o δ π n ks gs g))
      go nothing  e = none-here (λ { (_ , h) → off (trans (sym e) h) }) ∘≅ inverse (no-member _)
      go (just _) e = iso fst (λ c → c , e) (λ s → stops-once f δ t _ s) (λ _ → refl) ∘≅ alone (In-set m ws ρ) _
    in-one-from (split i p q) f δ π c = go (decided i δ) refl f c
      where
      go : (o : Maybe Bool) → decided i δ ≡ o → (f : Nat) → CoversC o m ws δ i (tree p) (tree q)
         → (Consistent m δ ws ρ × Halts (fateC α o f δ i (tree p) (tree q))) ≅ Some-of (In-set m ws ρ) (waiting (accountC o f δ π i p q))
      go (just false) u f       c           = in-one-from p f δ _ c
      go (just true)  u f       c           = in-one-from q f δ _ c
      go nothing      u zero    c           = iso fst (λ c → c , refl) (λ { (c , h) → cong (c ,_) (halts-once refl h) }) (λ _ → refl) ∘≅ alone (In-set m ws ρ) _
      go nothing      u (suc f) (n , c , d) = either-side f δ i (tree p) (tree q) u n ∘≅ (in-one-from p f _ _ c ⊎≅ in-one-from q f _ _ d)
        ∘≅ inverse (in-two _ (waiting (account f _ _ p)) _) ∘≅ same-list _ (sym (each-++ (account f _ _ p) _ waiting-in))

------------------------------------------------------------------------
-- For a run

module _ {A : Set} (m : Nat) (ws : Keys m) (δ : Decisions) (p : Plan A) (c : Covers m ws δ (tree p)) (f : Nat) where

  -- The assignment follows its own path to a halted end.
  Stopped-row : Bits m → Set
  Stopped-row ρ = Consistent m δ ws ρ × (halts (snd (fate (assigned m ws δ ρ) f δ (tree p))) ≡ true)

  Waits-in : Bits m → Set
  Waits-in ρ = Σ (Held A) λ h → (h ∈ waiting (account f δ [] p)) × In-set m ws ρ h

  partition : (ρ : Bits m) → Stopped-row ρ ≅ Waits-in ρ
  partition ρ = in-one-from m ws ρ δ p f δ [] c

  -- So no assignment is in two of the sets.
  apart : (ρ : Bits m) (s t : Waits-in ρ) → s ≡ t
  apart ρ s t = trans (sym (to-from F s)) (trans (cong (to F) (once (from F s) (from F t))) (to-from F t))
    where
    F = partition ρ
    once : (s t : Stopped-row ρ) → s ≡ t
    once (c , h) (d , k) = pair≡ (Consistent-unique m δ ws ρ c d) (unique _≟ᵇ_ h k)

  -- And each set is that of the halted ends that the item stands for.
  its-ends : (h : Held A) → h ∈ waiting (account f δ [] p) → (ρ : Bits m) → In-set m ws ρ h ≅ Some-of (λ r → Completes m ws δ r ρ) (stands-for δ h)
  its-ends h i ρ = one-item m ws ρ δ h (whole δ p f h i) (covered-from m ws ρ δ p f δ [] c h i)
