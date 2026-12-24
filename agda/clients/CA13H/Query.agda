{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13H: what a client asks of a store, without a list of its models. Three
-- things are kept apart: an unknown that is open, a problem without solutions, and a
-- run that stopped because its budget was spent.
module CA13H.Query where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import CA13H.Language
open import CA13H.Store

------------------------------------------------------------------------
-- 1. Some unknowns together: can they have these bits?

View : Nat → Set
View n = List (Var n × Bool)

pinned : {n : Nat} → View n → Problem n
pinned []             = []
pinned ((x , b) ∷ vs) = x is b ∷ pinned vs

-- The valuation shows these bits. What it gives the other unknowns isn't asked.
Shows : (n : Nat) → Val n → View n → Set
Shows n ρ []             = ⊤
Shows n ρ ((x , b) ∷ vs) = (look n ρ x ≡ b) × Shows n ρ vs

is-just : {A : Set} → Maybe A → Bool
is-just nothing  = false
is-just (just _) = true

can : (n : Nat) → Store n → View n → Bool
can n σ vs = is-just (tell-all n σ (pinned vs))

private
  shows-⇔ : (n : Nat) (ρ : Val n) (vs : View n) → All n ρ (pinned vs) ⇔ Shows n ρ vs
  shows-⇔ n ρ []             = (λ _ → tt) , λ _ → tt
  shows-⇔ n ρ ((x , b) ∷ vs) = (λ { (e , a) → e , fst (shows-⇔ n ρ vs) a }) , λ { (e , s) → e , snd (shows-⇔ n ρ vs) s }

  just-⇔ : (n : Nat) (r : Maybe (Store n)) {P : Val n → Set} → Exact n r P → (is-just r ≡ true) ⇔ Σ (Val n) P
  just-⇔ n nothing  e = (λ ()) , λ { (ρ , p) → ⊥-elim (e ρ p) }
  just-⇔ n (just τ) e = (λ _ → model n τ , fst (e (model n τ)) (model-in n τ)) , λ _ → refl

-- The answer is `true` exactly if some model shows these bits.
can-exact : (n : Nat) (σ : Store n) (vs : View n) → (can n σ vs ≡ true) ⇔ Σ (Val n) (λ ρ → In n ρ σ × Shows n ρ vs)
can-exact n σ vs = let f , g = just-⇔ n (tell-all n σ (pinned vs)) (tell-all-exact n σ (pinned vs)) in
  (λ e → let ρ , m , a = f e in ρ , m , fst (shows-⇔ n ρ vs) a) , λ { (ρ , m , s) → g (ρ , m , snd (shows-⇔ n ρ vs) s) }

-- For a problem: agreement with the meaning after projection to the view.
projected : (n : Nat) (cs : Problem n) (σ : Store n) → solve n cs ≡ just σ → (vs : View n)
          → (can n σ vs ≡ true) ⇔ Σ (Val n) (λ ρ → All n ρ cs × Shows n ρ vs)
projected n cs σ e vs = let f , g = can-exact n σ vs ; x = subst (λ r → Exact n r (λ ρ → All n ρ cs)) e (solve-exact n cs) in
  (λ t → let ρ , m , s = f t in ρ , fst (x ρ) m , s) , λ { (ρ , a , s) → g (ρ , snd (x ρ) a , s) }

------------------------------------------------------------------------
-- 2. Hiding the newest unknowns. No older one is defined by them, so it is enough to
-- drop their entries, and what remains is exactly the projection.

hide : (m n : Nat) → Store (m + n) → Store n
hide zero    n σ       = σ
hide (suc m) n (σ , _) = hide m n σ

rest : (m n : Nat) → Val (m + n) → Val n
rest zero    n ρ       = ρ
rest (suc m) n (ρ , _) = rest m n ρ

hide-exact : (m n : Nat) (σ : Store (m + n)) (ρ : Val n) → In n ρ (hide m n σ) ⇔ Σ (Val (m + n)) (λ ω → In (m + n) ω σ × (rest m n ω ≡ ρ))
hide-exact zero    n σ       ρ = (λ i → ρ , i , refl) , λ { (ω , i , e) → subst (λ ρ → In n ρ σ) e i }
hide-exact (suc m) n (σ , d) ρ = let f , g = hide-exact m n σ ρ in
  (λ i → let ω , j , e = f i ; b , x = some ω d in (ω , b) , (j , x) , e) , λ { ((ω , _) , (j , _) , e) → g (ω , j , e) }
  where
  some : (ω : Val (m + n)) (d : Maybe (Form (m + n))) → Σ Bool λ b → Defined (m + n) ω b d
  some ω nothing  = false , tt
  some ω (just f) = val (m + n) ω f , refl

------------------------------------------------------------------------
-- 3. One unknown: its bit, or open

data Reply : Set where
  known      : Bool → Reply
  unresolved : Reply

reply : Bool → Bool → Reply
reply true  true  = unresolved
reply true  false = known false
reply false _     = known true

ask : (n : Nat) → Store n → Var n → Reply
ask n σ x = reply (can n σ ((x , false) ∷ [])) (can n σ ((x , true) ∷ []))

Means : (n : Nat) → Store n → Var n → Reply → Set
Means n σ x (known b)  = (ρ : Val n) → In n ρ σ → look n ρ x ≡ b
Means n σ x unresolved = (b : Bool) → Σ (Val n) λ ρ → In n ρ σ × (look n ρ x ≡ b)

-- `known b` says that all models agree, and `unresolved` that two of them don't.
ask-means : (n : Nat) (σ : Store n) (x : Var n) → Means n σ x (ask n σ x)
ask-means n σ x = by _ _ (can-exact n σ ((x , false) ∷ [])) (can-exact n σ ((x , true) ∷ []))
  where
  Some : Bool → Set
  Some b = Σ (Val n) λ ρ → In n ρ σ × Shows n ρ ((x , b) ∷ [])

  never : {b : Bool} → (false ≡ true) ⇔ Some b → (ρ : Val n) → In n ρ σ → look n ρ x ≡ b → ⊥
  never h ρ m e = no (snd h (ρ , m , e , tt))
    where
    no : false ≡ true → ⊥
    no ()

  other : (a : Bool) → (a ≡ false → ⊥) → a ≡ true
  other true  h = refl
  other false h = ⊥-elim (h refl)

  other′ : (a : Bool) → (a ≡ true → ⊥) → a ≡ false
  other′ false h = refl
  other′ true  h = ⊥-elim (h refl)

  by : (p q : Bool) → (p ≡ true) ⇔ Some false → (q ≡ true) ⇔ Some true → Means n σ x (reply p q)
  by false q     f t = λ ρ m → other _ (never f ρ m)
  by true  false f t = λ ρ m → other′ _ (never t ρ m)
  by true  true  f t = λ { false → let ρ , m , e , _ = fst f refl in ρ , m , e ; true → let ρ , m , e , _ = fst t refl in ρ , m , e }

------------------------------------------------------------------------
-- 4. A budget: how many constraints may be told

data Progress (n : Nat) : Set where
  solved        : Store n → Progress n
  contradictory : Progress n
  stopped       : Store n → Problem n → Progress n

run      : (n : Nat) → Nat → Store n → Problem n → Progress n
run-rest : (n : Nat) → Nat → Maybe (Store n) → Problem n → Progress n
run n k       σ []       = solved σ
run n zero    σ (c ∷ cs) = stopped σ (c ∷ cs)
run n (suc k) σ (c ∷ cs) = run-rest n k (tell n σ c) cs
run-rest n k nothing  cs = contradictory
run-rest n k (just τ) cs = run n k τ cs

Says : (n : Nat) → Progress n → (Val n → Set) → Set
Says n (solved σ)     P = Exact n (just σ) P
Says n contradictory  P = Exact n nothing P
Says n (stopped σ cs) P = (ρ : Val n) → (In n ρ σ × All n ρ cs) ⇔ P ρ

-- A contradiction is one at any budget. A stopped run returns what it still owes, and
-- says nothing about whether there is a solution.
run-says : (n k : Nat) (σ : Store n) (cs : Problem n) → Says n (run n k σ cs) (λ ρ → In n ρ σ × All n ρ cs)
run-says n k       σ []       ρ = (λ m → m , tt) , fst
run-says n zero    σ (c ∷ cs) ρ = (λ x → x) , λ x → x
run-says n (suc k) σ (c ∷ cs) = later (tell n σ c) (tell-exact n σ c)
  where
  move : (P Q : Val n → Set) (r : Progress n) → ((ρ : Val n) → P ρ ⇔ Q ρ) → Says n r P → Says n r Q
  move P Q (solved τ)     h s = exact-⇔ n (just τ) h s
  move P Q contradictory  h s = exact-⇔ n nothing h s
  move P Q (stopped τ ds) h s ρ = (λ x → fst (h ρ) (fst (s ρ) x)) , λ q → snd (s ρ) (snd (h ρ) q)
  later : (r : Maybe (Store n)) → Exact n r (λ ρ → In n ρ σ × Sat n ρ c) → Says n (run-rest n k r cs) (λ ρ → In n ρ σ × (Sat n ρ c × All n ρ cs))
  later nothing  e ρ (m , s , _) = e ρ (m , s)
  later (just τ) e = move _ _ (run n k τ cs)
    (λ ρ → (λ { (m , a) → let i , s = fst (e ρ) m in i , s , a }) , λ { (i , s , a) → snd (e ρ) (i , s) , a }) (run-says n k τ cs)
