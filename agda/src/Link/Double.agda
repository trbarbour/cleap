{-# OPTIONS --safe --cubical-compatible #-}

-- The components that the examples use. The main one is `double`, with addition
-- as the function that it calls: both are the GENERATED programs, and the source
-- terms are those read from the declarations. The proofs are by induction on the
-- lifted argument, which is any value at all.
module Link.Double where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Supplies using (Below; own)
open import Kics.Examples hiding (one)
open import Meaning.Demand hiding (join)
open import Meaning.Answers using (pred)
open import Meaning.Approximation
open import Meaning.Decisions
open import Link.Runs
open import Link.Component

------------------------------------------------------------------------
-- Addition of parts: `Sum m q p`, to demand `p` of a sum is to demand `m` of the
-- first number and `q` of the second. The second one is not looked at before the
-- first has ended.

Sum Sum? : Natᵖ → Natᵖ → Natᵖ → Set
Sum? m q p = ((⊥ᵖ ≡ m) × ((⊥ᵖ ≡ q) × (⊥ᵖ ≡ p))) ⊎ Sum m q p
Sum ⊥ᵖ       q p = ⊥
Sum zeroᵖ    q p = Some nat q × (q ≡ p)
Sum (sucᵖ m) q p = Σ Natᵖ λ p′ → Sum? m q p′ × (sucᵖ p′ ≡ p)

sum-first : (m q p : Natᵖ) → Sum m q p → Some nat m
sum-first zeroᵖ    q p s = tt
sum-first (sucᵖ m) q p s = tt

-- It is the source meaning of `_+_`.
Adds : Natᵖ → Natᵖ → Natᵖ → Set
Adds m q p = ((tt , m) , q) ⊢ +ᴱ ⇓ (((tt , m) , q) , p)

private
  itself : (p : Natᵖ) → Some nat p → p ∈ partsᴺ p
  itself p s = parts-from nat p p s (reflᴺ p)

  -- The recursion for `m`, in any environment that holds `q` as its second value.
  Adding : (r q m : Natᵖ) → RecYield (∅ ▸ nat ▸ nat) nat → Set
  Adding r q = Recursion (∅ ▸ nat ▸ nat) nat (((tt , r) , q) ⊢ var here ⇓_) (λ n u → (((((tt , r) , q)) , n) , u) ⊢ sucᵉ (var here) ⇓_)

  adding-some : (r q m : Natᵖ) {y : RecYield (∅ ▸ nat ▸ nat) nat} → Adding r q m y → Some nat (snd (snd y))
  adding-some r q m = recursion-some (yields-some (var here) {ρ = ((tt , r) , q)})
    (λ {n} {u} → yields-some (sucᵉ (var here)) {ρ = ((((tt , r) , q) , n) , u)}) m

  adding : (r q m p : Natᵖ) → Sum m q p → Adding r q m (((tt , ⊥ᵖ) , q) , m , p)
  adding r q zeroᵖ    p (s , e) = (((tt , ⊥ᵖ) , q) , p) , (p , subst (_∈ partsᴺ q) e (itself q s) , pair≡ (cong ((tt , ⊥ᵖ) ,_) (sym e)) refl) , refl
  adding r q (sucᵖ m) p (p′ , inl (e , f , g) , h) =
    (((tt , ⊥ᵖ) , ⊥ᵖ) , ⊥ᵖ , ⊥ᵖ) , inl refl , ((((((tt , ⊥ᵖ) , ⊥ᵖ) , ⊥ᵖ) , ⊥ᵖ)) , sucᵖ ⊥ᵖ) , ((_ , ⊥ᵖ) , inl refl , refl) , refl ,
    pair≡ (cong ((tt , ⊥ᵖ) ,_) f) (pair≡ (cong sucᵖ e) (trans (cong sucᵖ g) h))
  adding r q (sucᵖ m) p (p′ , inr s , h) =
    (((tt , ⊥ᵖ) , q) , m , p′) , inr (adding r q m p′ s) , (((((tt , ⊥ᵖ) , ⊥ᵖ) , ⊥ᵖ) , p′) , sucᵖ p′) ,
    ((_ , p′) , inr (p′ , itself p′ (adding-some r q m (adding r q m p′ s)) , refl) , refl) , refl ,
    pair≡ (cong ((tt , ⊥ᵖ) ,_) (join-⊥ q)) (pair≡ (cong sucᵖ (join-⊥ m)) h)

  added : (r q m m′ p : Natᵖ) (Θ : Env (∅ ▸ nat ▸ nat)) → Adding r q m (Θ , m′ , p) → m′ ≡ m → Σ Natᵖ λ q′ → (((tt , ⊥ᵖ) , q′) ≡ Θ) × Sum m q′ p
  added r q zeroᵖ m′ p Θ (_ , (p′ , n , refl) , e) u =
    p′ , cong fst e , fst (parts-to nat p′ q n) , cong (λ y → snd (snd y)) e
  added r q (sucᵖ m) m′ p Θ (_ , inl refl , _ , (_ , inl refl , refl) , w , e) u =
    ⊥ᵖ , cong fst e , ⊥ᵖ , inl (cong pred (trans (cong (λ y → fst (snd y)) e) u) , refl , refl) , cong (λ y → snd (snd y)) e
  added r q (sucᵖ m) m′ p Θ (_ , inl refl , _ , (_ , inr (p′ , n , refl) , refl) , w , e) u = ⊥-elim n
  added r q (sucᵖ m) m′ p Θ (_ , inr d , _ , (_ , inl refl , refl) , w , e) u =
    ⊥-elim (subst (Some nat) (sym w) (adding-some r q m d))
  added r q (sucᵖ m) m′ p Θ (y , inr d , _ , (_ , inr (p′ , n , refl) , refl) , w , e) u
    with added r q m (fst (snd y)) (snd (snd y)) (fst y) d (trans (sym (join-⊥ (fst (snd y)))) (cong pred (trans (cong (λ y → fst (snd y)) e) u)))
  ... | q′ , f , s = q′ , trans (cong (λ { ((_ , a) , b) → (tt , a) , b }) f) (trans (trans-join (fst y)) (cong fst e)) ,
                     snd (snd y) , inr s , trans (cong sucᵖ (sym w)) (cong (λ y → snd (snd y)) e)
    where
    trans-join : (Δ : Env (∅ ▸ nat ▸ nat)) → Δ ≡ Meaning.Demand.join (∅ ▸ nat ▸ nat) Δ ((tt , ⊥ᵖ) , ⊥ᵖ)
    trans-join ((_ , a) , b) = sym (pair≡ (pair≡ refl (join-⊥ a)) (join-⊥ b))

sum-adds : (m q p : Natᵖ) → Sum m q p → Adds m q p
sum-adds m q p s = (((tt , m) , ⊥ᵖ) , m) , (m , itself m (sum-first m q p s) , refl) , (((tt , ⊥ᵖ) , q) , m , p) , adding m q m p s , refl ,
  cong (λ a → ((tt , a) , q) , p) (join-⊥ m)

adds-sum : (m q p : Natᵖ) → Adds m q p → Sum m q p
adds-sum m q p (_ , (m₁ , n , refl) , (Θ , m′ , p′) , d , u , e) with added m q m₁ m′ p′ Θ d u
... | q′ , refl , s = move₃ (trans (sym (join-⊥ m₁)) (cong (λ y → snd (fst (fst y))) e)) (cong (λ y → snd (fst y)) e) (cong snd e) s
  where
  move₃ : {m m′ q q′ p p′ : Natᵖ} → m ≡ m′ → q ≡ q′ → p ≡ p′ → Sum m q p → Sum m′ q′ p′
  move₃ refl refl refl s = s

------------------------------------------------------------------------
-- The generated `_+ᴸ_`, for any two arguments. They may hold the same choices,
-- and choices that have been decided: the second run starts from what the first
-- one has decided.

Both : Decisions → Natᴸ → Natᴸ → Natᵖ → Natᵖ → Decisions → Set
Both δ t u m q ω = Σ Decisions λ θ → Reach? δ t m θ × Reach? θ u q ω

private
  evaluated : (δ ω : Decisions) (t : Natᴸ) (p : Natᵖ) → Some nat p → Reach? δ t p ω → Reach δ t p ω
  evaluated δ ω t p s (inl _ , e , _) = ⊥-elim (subst (Some nat) (sym e) s)
  evaluated δ ω t p s (inr a , e)     = a , e

  skipped : (δ ω : Decisions) (t : Natᴸ) → Reach? δ t ⊥ᵖ ω → δ ≡ ω
  skipped δ ω t (inl _ , _ , f) = f
  skipped δ ω t (inr a , e , _) = ⊥-elim (subst (Some nat) e (part-some δ t a))

add-to : (s : Supply) (δ ω : Decisions) (t u : Natᴸ) (p : Natᵖ) → Reach δ ((s +ᴸ t) u) p ω
       → Σ Natᵖ λ m → Σ Natᵖ λ q → Both δ t u m q ω × Sum m q p
add-to s δ ω zeroᴸ u p (a , e , f) = zeroᵖ , p , (δ , (inr tt , refl , refl) , (inr a , e , f)) , subst (Some nat) e (part-some δ u a) , refl
add-to s δ ω failᴺ u p (() , _)
add-to s δ ω (sucᴸ t) u p (inl _ , e , f) =
  sucᵖ ⊥ᵖ , ⊥ᵖ , (δ , (inr (inl tt) , refl , refl) , (inl tt , refl , f)) , ⊥ᵖ , inl (refl , refl , refl) , e
add-to s δ ω (sucᴸ t) u p (inr a , e , f) with add-to (left (left s)) δ ω t u _ (a , refl , f)
... | m , q , (θ , (b , g , h) , c) , x = sucᵖ m , q , (θ , (inr b , cong sucᵖ g , h) , c) , _ , inr x , e
add-to s δ ω (choiceᴺ i l r) u p a = go (way δ i ((s +ᴸ l) u) ((s +ᴸ r) u) a)
  where
  go : Way δ i ((s +ᴸ l) u) ((s +ᴸ r) u) p ω → Σ Natᵖ λ m → Σ Natᵖ λ q → Both δ (choiceᴺ i l r) u m q ω × Sum m q p
  go (old false e a) with add-to s δ ω l u p a
  ... | m , q , (θ , b , c) , x = m , q , (θ , go-on δ _ (enter δ i l r false e (evaluated δ θ l m (sum-first m q p x) b)) , c) , x
  go (old true e a) with add-to s δ ω r u p a
  ... | m , q , (θ , b , c) , x = m , q , (θ , go-on δ _ (enter δ i l r true e (evaluated δ θ r m (sum-first m q p x) b)) , c) , x
  go (new false e a) with add-to s ((i , false) ∷ δ) ω l u p a
  ... | m , q , (θ , b , c) , x = m , q , (θ , go-on δ _ (choose δ i l r false e (evaluated _ θ l m (sum-first m q p x) b)) , c) , x
  go (new true e a) with add-to s ((i , true) ∷ δ) ω r u p a
  ... | m , q , (θ , b , c) , x = m , q , (θ , go-on δ _ (choose δ i l r true e (evaluated _ θ r m (sum-first m q p x) b)) , c) , x

add-from : (s : Supply) (δ θ ω : Decisions) (t u : Natᴸ) (m q p : Natᵖ) → Reach δ t m θ → Reach? θ u q ω → Sum m q p → Reach δ ((s +ᴸ t) u) p ω
add-from s δ θ ω failᴺ u m q p (() , _) c x
add-from s δ θ ω zeroᴸ u m q p (_ , refl , refl) c (y , refl) = evaluated δ ω u q y c
add-from s δ θ ω (sucᴸ t) u m q p (inl _ , refl , refl) c (_ , inl (_ , refl , refl) , e) = inl tt , e , skipped δ ω u c
add-from s δ θ ω (sucᴸ t) u m q p (inl _ , refl , refl) c (_ , inr () , e)
add-from s δ θ ω (sucᴸ t) u m q p (inr b , refl , f) c (_ , inl (g , _) , e) = ⊥-elim (subst (Some nat) (sym g) (part-some δ t b))
add-from s δ θ ω (sucᴸ t) u m q p (inr b , refl , f) c (p′ , inr x , e) with add-from (left (left s)) δ θ ω t u _ q p′ (b , refl , f) c x
... | a , g , h = inr a , trans (cong sucᵖ g) e , h
add-from s δ θ ω (choiceᴺ i l r) u m q p b c x = go (way δ i l r b)
  where
  go : Way δ i l r m θ → Reach δ (choiceᴺ i ((s +ᴸ l) u) ((s +ᴸ r) u)) p ω
  go (old false e b) = enter δ i _ _ false e (add-from s δ θ ω l u m q p b c x)
  go (old true e b)  = enter δ i _ _ true e (add-from s δ θ ω r u m q p b c x)
  go (new false e b) = choose δ i _ _ false e (add-from s _ θ ω l u m q p b c x)
  go (new true e b)  = choose δ i _ _ true e (add-from s _ θ ω r u m q p b c x)

-- It holds only what its arguments hold.
add-holds : (s : Supply) (t u : Natᴸ) (i : ID) → i inside (s +ᴸ t) u → (i inside t) ⊎ (i inside u)
add-holds s zeroᴸ u i o = inr o
add-holds s failᴺ u i ()
add-holds s (sucᴸ t) u i o = add-holds (left (left s)) t u i o
add-holds s (choiceᴺ j l r) u i (inl e) = inl (inl e)
add-holds s (choiceᴺ j l r) u i (inr (inl o)) with add-holds s l u i o
... | inl x = inl (inr (inl x))
... | inr x = inr x
add-holds s (choiceᴺ j l r) u i (inr (inr o)) with add-holds s r u i o
... | inl x = inl (inr (inr x))
... | inr x = inr x

------------------------------------------------------------------------
-- `double x = x + x`: the two demands of the one `x` are joined

double-uses : (m q r p : Natᵖ) → Joined m q r → Sum m q p → Uses doubleᴱ r p
double-uses m q r p (x , y , j) s =
  ((tt , r) , ((tt , m) , q)) ,
  (((tt , m) , (tt , m)) , (((tt , ⊥ᵖ) , tt) , refl , ((tt , m) , m) , use m x , refl) ,
    ((tt , q) , q) , use q y , cong (λ a → (tt , a) , ((tt , m) , q)) j) ,
  (((tt , m) , q) , p) , sum-adds m q p s , refl , refl
  where
  use : (m : Natᵖ) → m ⊑ᴺ r → (tt , r) ⊢ var here ⇓? ((tt , m) , m)
  use m b with some? nat m
  ... | inl refl = inl refl
  ... | inr z    = inr (m , parts-from nat m r z b , refl)

uses-double : (r p : Natᵖ) → Uses doubleᴱ r p → Σ Natᵖ λ m → Σ Natᵖ λ q → Joined m q r × Sum m q p
uses-double r p (_ , (_ , (_ , refl , (Δ , m) , d , refl) , (Θ , q) , c , refl) , (_ , p′) , k , refl , g) =
  m , q , (snd (used d) , snd (used c) , trans (cong₂ (sym (fst (used d))) (sym (fst (used c)))) (cong (λ y → snd (fst y)) g)) ,
  subst (Sum m q) (cong snd g) (adds-sum m q p′ k)
  where
  cong₂ : {a a′ b b′ : Natᵖ} → a ≡ a′ → b ≡ b′ → joinᴺ a b ≡ joinᴺ a′ b′
  cong₂ refl refl = refl
  -- A variable is demanded as far as its value is.
  used : {Δ : Env (∅ ▸ nat)} {m : Natᵖ} → (tt , r) ⊢ var here ⇓? (Δ , m) → (snd Δ ≡ m) × (m ⊑ᴺ r)
  used (inl e) = trans (sym (cong (λ y → snd (fst y)) e)) (cong snd e) , subst (_⊑ᴺ r) (cong snd e) tt
  used (inr (p , n , e)) = trans (sym (cong (λ y → snd (fst y)) e)) (cong snd e) , subst (_⊑ᴺ r) (cong snd e) (snd (parts-to nat p r n))

-- The generated `doubleᴸ` at one part and one set of decisions. Both sides hold
-- at most one element: on the right, runs that end with the same decisions reach
-- parts of one value, and then the source allows one demand (`demand-once`).
doubled : (s : Supply) (t : Natᴸ) (δ ω : Decisions) (p : Natᵖ)
        → Reach δ (doubleᴸ s t) p ω ≅ Σ Natᵖ λ r → Reach? δ t r ω × Uses doubleᴱ r p
doubled s t δ ω p = by-prop here-once there-once forth back
  where
  forth : Reach δ (doubleᴸ s t) p ω → Σ Natᵖ λ r → Reach? δ t r ω × Uses doubleᴱ r p
  forth a with add-to (left s) δ ω t t p a
  ... | m , q , (θ , b , c) , x with merge? δ θ ω t m q b c
  ...   | r , d , j = r , d , double-uses m q r p j x

  back : Σ Natᵖ (λ r → Reach? δ t r ω × Uses doubleᴱ r p) → Reach δ (doubleᴸ s t) p ω
  back (r , d , u) with uses-double r p u
  ... | m , q , j , x with split? δ ω t m q r j d
  ...   | θ , b , c = add-from (left s) δ θ ω t t m q p (evaluated δ θ t m (sum-first m q p x) b) c x

  here-once : Prop (Reach δ (doubleᴸ s t) p ω)
  here-once a b = cong (λ x → strip x a) {go-on δ _ a} {go-on δ _ b} (reach-prop δ (doubleᴸ s t) p ω (go-on δ _ a) (go-on δ _ b))
    where
    strip : Reach? δ (doubleᴸ s t) p ω → Reach δ (doubleᴸ s t) p ω → Reach δ (doubleᴸ s t) p ω
    strip (inl _ , _)     z = z
    strip (inr a , e , f) z = a , e , f

  there-once : Prop (Σ Natᵖ λ r → Reach? δ t r ω × Uses doubleᴱ r p)
  there-once (r , (a , e , f) , u) (r′ , (a′ , e′ , f′) , u′) = go same (a , e , f) u (a′ , e′ , f′) u′
    where
    fit : Fitsᴺ r r′
    fit = fits≡ (sym e) (sym e′) (runs-fit? ω δ δ t a a′ (subst (λ z → Into z ω) (sym f) λ _ _ e → e) (subst (λ z → Into z ω) (sym f′) λ _ _ e → e))
    same : r ≡ r′
    same = cong snd (demand-once doubleᴱ u u′ (tt , fit) (quiet-same doubleᴱ _ u u′) refl)
    go : {r r′ : Natᵖ} → r ≡ r′ → (d : Reach? δ t r ω) (u : Uses doubleᴱ r p) (d′ : Reach? δ t r′ ω) (u′ : Uses doubleᴱ r′ p)
       → _≡_ {A = Σ Natᵖ λ r → Reach? δ t r ω × Uses doubleᴱ r p} (r , d , u) (r′ , d′ , u′)
    go refl d u d′ u′ = cong (_ ,_) (pair≡ (reach-prop δ t _ ω d d′) (quiet-once doubleᴱ _ u u′))

-- `double` allocates nothing, so it needs neither premise, and what it decides
-- is exactly what its one demand of the argument decides.
double-component : Component doubleᴱ doubleᴸ
double-component = record
  { runs  = λ s t δ p _ _ → Σ≅ (λ ω → doubled s t δ ω p) ∘≅ iso
      (λ { (ω , r , a , u) → r , (ω , a) , u }) (λ { (r , (ω , a) , u) → ω , r , a , u }) (λ _ → refl) (λ _ → refl)
  ; seen  = λ _ _ _ _ _ _ _ _ _ → refl
  ; holds = λ s t i o → one-of (add-holds (left s) t t i o)
  }
  where
  one-of : {A B : Set} → A ⊎ A → A ⊎ B
  one-of (inl a) = inl a
  one-of (inr a) = inl a
