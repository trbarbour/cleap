{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19D: both alternatives in one store. A client that asks whether two alternatives
-- are possible with the same visible bits needs the local bits of both at once. The second
-- alternative is renamed past the local bits of the first. Then the joint answer, hidden,
-- has exactly the visible rows that fit both.
module CA19D.Apart where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import CA13H.Language
open import CA15D.Rows using (map)
open import CA15D.Answer using (Answer)
open import CA15D.Exact using (rest; Instance; Instance?; pair≡)
open import CA19D.Spec
open import CA19D.Hide
open import CA19D.Commute using (cong₂)
open import CA19D.Counts using (Fits; hide-means; extended-means)

-- The second alternative's own bits stay the newest ones. Visible bits go past the first
-- alternative's bits.
apart : (m₁ m₂ : Nat) {j : Nat} → Var (m₂ + j) → Var (m₂ + (m₁ + j))
apart m₁ zero     x        = skip m₁ x
apart m₁ (suc m₂) (inl _)  = inl tt
apart m₁ (suc m₂) (inr x)  = inr (apart m₁ m₂ x)

-- Any renaming can be tried here. The right one is `apart`.
beside-by : {j : Nat} (b₁ b₂ : Branch j) → (Var (locals b₂ + j) → Var (locals b₂ + (locals b₁ + j))) → Answer j → Maybe (Answer (locals b₂ + (locals b₁ + j)))
beside-by b₁ b₂ f a = after (extended b₁ a) (extended (branch (locals b₂) (map (rename f) (says b₂))))

joint : {j : Nat} (b₁ b₂ : Branch j) → Answer j → Maybe (Answer (locals b₂ + (locals b₁ + j)))
joint b₁ b₂ = beside-by b₁ b₂ (apart (locals b₁) (locals b₂))

both-hidden : {j : Nat} (m₁ m₂ : Nat) → Answer (m₂ + (m₁ + j)) → Answer j
both-hidden m₁ m₂ a = hide m₁ (hide m₂ a)

------------------------------------------------------------------------
-- The same by valuations: leave the first alternative's bits out, or put them in

pull : (m₁ m₂ : Nat) {j : Nat} → Val (m₂ + (m₁ + j)) → Val (m₂ + j)
pull m₁ zero     {j} ψ = rest m₁ j ψ
pull m₁ (suc m₂) (ψ , b) = pull m₁ m₂ ψ , b

paste : (m₁ m₂ : Nat) {j : Nat} → Val (m₂ + j) → Val (m₁ + j) → Val (m₂ + (m₁ + j))
paste m₁ zero     φ       θ = θ
paste m₁ (suc m₂) (φ , b) θ = paste m₁ m₂ φ θ , b

rest-paste : (m₁ m₂ : Nat) {j : Nat} (φ : Val (m₂ + j)) (θ : Val (m₁ + j)) → rest m₂ (m₁ + j) (paste m₁ m₂ φ θ) ≡ θ
rest-paste m₁ zero     φ       θ = refl
rest-paste m₁ (suc m₂) (φ , b) θ = rest-paste m₁ m₂ φ θ

pull-paste : (m₁ m₂ : Nat) {j : Nat} (φ : Val (m₂ + j)) (θ : Val (m₁ + j)) → rest m₁ j θ ≡ rest m₂ j φ → pull m₁ m₂ (paste m₁ m₂ φ θ) ≡ φ
pull-paste m₁ zero     φ       θ e = e
pull-paste m₁ (suc m₂) (φ , b) θ e = pair≡ (pull-paste m₁ m₂ φ θ e) refl

rest-pull : (m₁ m₂ : Nat) {j : Nat} (ψ : Val (m₂ + (m₁ + j))) → rest m₂ j (pull m₁ m₂ ψ) ≡ rest m₁ j (rest m₂ (m₁ + j) ψ)
rest-pull m₁ zero     ψ       = refl
rest-pull m₁ (suc m₂) (ψ , b) = rest-pull m₁ m₂ ψ

look-apart : (m₁ m₂ : Nat) {j : Nat} (ψ : Val (m₂ + (m₁ + j))) (x : Var (m₂ + j)) → look (m₂ + (m₁ + j)) ψ (apart m₁ m₂ x) ≡ look (m₂ + j) (pull m₁ m₂ ψ) x
look-apart m₁ zero     ψ       x       = CA19D.Counts.look-skip m₁ ψ x
look-apart m₁ (suc m₂) (ψ , b) (inl _) = refl
look-apart m₁ (suc m₂) (ψ , b) (inr x) = look-apart m₁ m₂ ψ x

all-apart : (m₁ m₂ : Nat) {j : Nat} (ψ : Val (m₂ + (m₁ + j))) (cs : Problem (m₂ + j))
          → All (m₂ + (m₁ + j)) ψ (map (rename (apart m₁ m₂)) cs) ⇔ All (m₂ + j) (pull m₁ m₂ ψ) cs
all-apart m₁ m₂     ψ []       = (λ _ → tt) , λ _ → tt
all-apart m₁ m₂ {j} ψ (c ∷ cs) = let f , g = one c ; f′ , g′ = all-apart m₁ m₂ ψ cs in (λ { (p , l) → f p , f′ l }) , λ { (p , l) → g p , g′ l }
  where
  one : (c : Atom (m₂ + j)) → Sat (m₂ + (m₁ + j)) ψ (rename (apart m₁ m₂) c) ⇔ Sat (m₂ + j) (pull m₁ m₂ ψ) c
  one (x is b) = let e = look-apart m₁ m₂ ψ x in (λ p → trans (sym e) p) , λ p → trans e p
  one (x ≐ y)  = let e = look-apart m₁ m₂ ψ x ; e′ = look-apart m₁ m₂ ψ y in (λ p → trans (sym e) (trans p e′)) , λ p → trans e (trans p (sym e′))
  one (x ≢ y)  = let e = look-apart m₁ m₂ ψ x ; e′ = look-apart m₁ m₂ ψ y in (λ h p → h (trans e (trans p (sym e′)))) , λ h p → h (trans (sym e) (trans p e′))

------------------------------------------------------------------------

both-fit : {j : Nat} (b₁ b₂ : Branch j) (a : Answer j) (v : Val j)
         → Instance? (map? (both-hidden (locals b₁) (locals b₂)) (joint b₁ b₂ a)) v ⇔ (Instance a v × (Fits b₁ v × Fits b₂ v))
both-fit {j} b₁@(branch m₁ cs₁) b₂@(branch m₂ cs₂) a v = by (extended b₁ a) (extended-means b₁ a)
  where
  b₂′ : Branch (m₁ + j)
  b₂′ = branch m₂ (map (rename (apart m₁ m₂)) cs₂)
  there : (x : Answer (m₁ + j)) → ((θ : Val (m₁ + j)) → Instance x θ ⇔ (Instance a (rest m₁ j θ) × All (m₁ + j) θ cs₁))
        → (t : Maybe (Answer (m₂ + (m₁ + j)))) → ((ψ : Val (m₂ + (m₁ + j))) → Instance? t ψ ⇔ (Instance x (rest m₂ (m₁ + j) ψ) × All (m₂ + (m₁ + j)) ψ (says b₂′)))
        → Instance? (map? (both-hidden m₁ m₂) t) v ⇔ (Instance a v × (Fits b₁ v × Fits b₂ v))
  there x h nothing  g = (λ ()) , λ { (i , (θ , p , l) , (φ , q , l′)) → let e = pull-paste m₁ m₂ φ θ (trans p (sym q)) in
    snd (g (paste m₁ m₂ φ θ))
      ( subst (Instance x) (sym (rest-paste m₁ m₂ φ θ)) (snd (h θ) (subst (Instance a) (sym p) i , l))
      , snd (all-apart m₁ m₂ (paste m₁ m₂ φ θ) cs₂) (subst (λ φ → All (m₂ + j) φ cs₂) (sym e) l′)) }
  there x h (just y) g =
    (λ i → let θ , i₁ , p = fst (hide-means m₁ (hide m₂ y) v) i
               ψ , i₂ , q = fst (hide-means m₂ y θ) i₁
               i₃ , l′ = fst (g ψ) i₂
               i₄ , l  = fst (h θ) (subst (Instance x) q i₃)
           in subst (Instance a) p i₄ , (θ , p , l) ,
              (pull m₁ m₂ ψ , trans (rest-pull m₁ m₂ ψ) (trans (cong (rest m₁ j) q) p) , fst (all-apart m₁ m₂ ψ cs₂) l′)) ,
    λ { (i , (θ , p , l) , (φ , q , l′)) → let ψ = paste m₁ m₂ φ θ ; e = pull-paste m₁ m₂ φ θ (trans p (sym q)) in
      snd (hide-means m₁ (hide m₂ y) v) (θ ,
        snd (hide-means m₂ y θ) (ψ , snd (g ψ)
          ( subst (Instance x) (sym (rest-paste m₁ m₂ φ θ)) (snd (h θ) (subst (Instance a) (sym p) i , l))
          , snd (all-apart m₁ m₂ ψ cs₂) (subst (λ φ → All (m₂ + j) φ cs₂) (sym e) l′)) , rest-paste m₁ m₂ φ θ) , p) }
  by : (t : Maybe (Answer (m₁ + j))) → ((θ : Val (m₁ + j)) → Instance? t θ ⇔ (Instance a (rest m₁ j θ) × All (m₁ + j) θ cs₁))
     → Instance? (map? (both-hidden m₁ m₂) (after t (extended b₂′))) v ⇔ (Instance a v × (Fits b₁ v × Fits b₂ v))
  by nothing  h = (λ ()) , λ { (i , (θ , p , l) , _) → snd (h θ) (subst (Instance a) (sym p) i , l) }
  by (just x) h = there x h (extended b₂′ x) (extended-means b₂′ x)
