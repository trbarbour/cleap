{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13H: the delayed store. Each unknown is open, or defined by OLDER ones: as a
-- bit, or as an older unknown or its negation. So a store has no cycles and can't be
-- contradictory, by its type. A contradiction is the absence of a store.
--
-- The fragment: conjunctions of `x is b`, `x ≐ y` and `x ≢ y`. It has no disjunction.
module CA13H.Store where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import CA13H.Language

not : Bool → Bool
not true  = false
not false = true

xor : Bool → Bool → Bool
xor true  b = not b
xor false b = b

-- A bit, or an unknown, negated if the first component is `true`.
Form : Nat → Set
Form n = Bool × Maybe (Var n)

val : (n : Nat) → Val n → Form n → Bool
val n ρ (p , nothing) = p
val n ρ (p , just x)  = xor p (look n ρ x)

Store : Nat → Set
Store zero    = ⊤
Store (suc n) = Store n × Maybe (Form n)

Defined : (n : Nat) → Val n → Bool → Maybe (Form n) → Set
Defined n ρ b nothing  = ⊤
Defined n ρ b (just f) = b ≡ val n ρ f

-- The valuations that a store stands for.
In : (n : Nat) → Val n → Store n → Set
In zero    ρ       σ       = ⊤
In (suc n) (ρ , b) (σ , d) = In n ρ σ × Defined n ρ b d

-- Nothing is known yet.
start : (n : Nat) → Store n
start zero    = tt
start (suc n) = start n , nothing

------------------------------------------------------------------------
-- Adding an equation between two forms

negated : {n : Nat} → Bool → Form n → Form n
negated p (q , x) = xor p q , x

-- Does the form speak of the newest unknown? If not, it is a form of the older ones.
top : (n : Nat) → Form (suc n) → Bool ⊎ Form n
top n (p , nothing)      = inr (p , nothing)
top n (p , just (inl _)) = inl p
top n (p , just (inr x)) = inr (p , just x)

lower : (n : Nat) → Form n → Bool ⊎ Form n → Form n
lower n h (inl p) = negated p h
lower n h (inr f) = f

with-newest : {n : Nat} → Maybe (Form n) → Maybe (Store n) → Maybe (Store (suc n))
with-newest d nothing  = nothing
with-newest d (just σ) = just (σ , d)

meet     : (n : Nat) → Store n → Form n → Form n → Maybe (Store n)
meet-top : (n : Nat) → Store n → Maybe (Form n) → Bool ⊎ Form n → Bool ⊎ Form n → Maybe (Store (suc n))
meet zero    σ       (true  , nothing) (true  , nothing) = just tt
meet zero    σ       (false , nothing) (false , nothing) = just tt
meet zero    σ       (true  , nothing) (false , nothing) = nothing
meet zero    σ       (false , nothing) (true  , nothing) = nothing
meet (suc n) (σ , d) f g = meet-top n σ d (top n f) (top n g)
meet-top n σ (just h) f            g            = with-newest (just h) (meet n σ (lower n h f) (lower n h g))
meet-top n σ nothing  (inr f)      (inr g)      = with-newest nothing (meet n σ f g)
meet-top n σ nothing  (inl p)      (inr g)      = just (σ , just (negated p g))
meet-top n σ nothing  (inr f)      (inl q)      = just (σ , just (negated q f))
meet-top n σ nothing  (inl true)   (inl true)   = just (σ , nothing)
meet-top n σ nothing  (inl false)  (inl false)  = just (σ , nothing)
meet-top n σ nothing  (inl true)   (inl false)  = nothing
meet-top n σ nothing  (inl false)  (inl true)   = nothing

-- A constraint as an equation.
sides : {n : Nat} → Atom n → Form n × Form n
sides (x is b) = (false , just x) , (b , nothing)
sides (x ≐ y)  = (false , just x) , (false , just y)
sides (x ≢ y)  = (false , just x) , (true , just y)

tell : (n : Nat) → Store n → Atom n → Maybe (Store n)
tell n σ c = meet n σ (fst (sides c)) (snd (sides c))

tell-all  : (n : Nat) → Store n → Problem n → Maybe (Store n)
tell-rest : (n : Nat) → Maybe (Store n) → Problem n → Maybe (Store n)
tell-all n σ []       = just σ
tell-all n σ (c ∷ cs) = tell-rest n (tell n σ c) cs
tell-rest n nothing  cs = nothing
tell-rest n (just τ) cs = tell-all n τ cs

solve : (n : Nat) → Problem n → Maybe (Store n)
solve n = tell-all n (start n)

------------------------------------------------------------------------
-- What an update must do: a store stands for exactly the valuations with `P`, and no
-- store means that there are none.

Exact : (n : Nat) → Maybe (Store n) → (Val n → Set) → Set
Exact n nothing  P = (ρ : Val n) → P ρ → ⊥
Exact n (just τ) P = (ρ : Val n) → In n ρ τ ⇔ P ρ

exact-⇔ : (n : Nat) (r : Maybe (Store n)) {P Q : Val n → Set} → ((ρ : Val n) → P ρ ⇔ Q ρ) → Exact n r P → Exact n r Q
exact-⇔ n nothing  h e = λ ρ q → e ρ (snd (h ρ) q)
exact-⇔ n (just τ) h e = λ ρ → (λ m → fst (h ρ) (fst (e ρ) m)) , λ q → snd (e ρ) (snd (h ρ) q)

private
  not-not : (b : Bool) → not (not b) ≡ b
  not-not true  = refl
  not-not false = refl

  not-same : (b : Bool) → not b ≡ b → ⊥
  not-same true  ()
  not-same false ()

  xor-not : (p b : Bool) → xor (not p) b ≡ not (xor p b)
  xor-not true  b = sym (not-not b)
  xor-not false b = refl

  -- Negating twice is nothing, so an equation can be solved for the newest unknown.
  turn : (p a b : Bool) → xor p a ≡ b ⇔ a ≡ xor p b
  turn true  a b = (λ e → trans (sym (not-not a)) (cong not e)) , λ e → trans (cong not e) (not-not b)
  turn false a b = (λ e → e) , λ e → e

  val-negated : (n : Nat) (ρ : Val n) (p : Bool) (f : Form n) → val n ρ (negated p f) ≡ xor p (val n ρ f)
  val-negated n ρ p     (q     , nothing) = refl
  val-negated n ρ true  (q     , just x)  = xor-not q (look n ρ x)
  val-negated n ρ false (q     , just x)  = refl

  -- The value of a form of the larger context.
  val-top : (n : Nat) → Val n → Bool → Bool ⊎ Form n → Bool
  val-top n ρ b (inl p) = xor p b
  val-top n ρ b (inr f) = val n ρ f

  top-val : (n : Nat) (ρ : Val n) (b : Bool) (f : Form (suc n)) → val-top n ρ b (top n f) ≡ val (suc n) (ρ , b) f
  top-val n ρ b (p , nothing)      = refl
  top-val n ρ b (p , just (inl _)) = refl
  top-val n ρ b (p , just (inr x)) = refl

  lower-val : (n : Nat) (ρ : Val n) (b : Bool) (h : Form n) (f : Bool ⊎ Form n) → b ≡ val n ρ h → val n ρ (lower n h f) ≡ val-top n ρ b f
  lower-val n ρ b h (inl p) e = trans (val-negated n ρ p h) (cong (xor p) (sym e))
  lower-val n ρ b h (inr f) e = refl

  -- Equal pairs of ends make the same equation.
  ends : {a a′ b b′ : Bool} → a ≡ a′ → b ≡ b′ → (a ≡ b) ⇔ (a′ ≡ b′)
  ends p q = (λ e → trans (sym p) (trans e q)) , λ e → trans p (trans e (sym q))

with-newest-exact : (n : Nat) (d : Maybe (Form n)) (r : Maybe (Store n)) {P : Val n → Set} → Exact n r P
                  → Exact (suc n) (with-newest d r) (λ { (ρ , b) → P ρ × Defined n ρ b d })
with-newest-exact n d nothing  e (ρ , b) (p , _) = e ρ p
with-newest-exact n d (just τ) e (ρ , b) = (λ { (m , x) → fst (e ρ) m , x }) , λ { (p , x) → snd (e ρ) p , x }

-- Adding an equation is intersecting with its solutions.
meet-exact : (n : Nat) (σ : Store n) (f g : Form n) → Exact n (meet n σ f g) (λ ρ → In n ρ σ × (val n ρ f ≡ val n ρ g))
meet-top-exact : (n : Nat) (σ : Store n) (d : Maybe (Form n)) (f g : Bool ⊎ Form n)
               → Exact (suc n) (meet-top n σ d f g) (λ { (ρ , b) → (In n ρ σ × Defined n ρ b d) × (val-top n ρ b f ≡ val-top n ρ b g) })
meet-exact zero σ (true  , nothing) (true  , nothing) ρ = (λ _ → tt , refl) , λ _ → tt
meet-exact zero σ (false , nothing) (false , nothing) ρ = (λ _ → tt , refl) , λ _ → tt
meet-exact zero σ (true  , nothing) (false , nothing) ρ (_ , ())
meet-exact zero σ (false , nothing) (true  , nothing) ρ (_ , ())
meet-exact (suc n) (σ , d) f g = exact-⇔ (suc n) (meet-top n σ d (top n f) (top n g))
  (λ { (ρ , b) → let e = ends (top-val n ρ b f) (top-val n ρ b g) in (λ { (m , x) → m , fst e x }) , λ { (m , x) → m , snd e x } })
  (meet-top-exact n σ d (top n f) (top n g))
meet-top-exact n σ (just h) f g = exact-⇔ (suc n) (with-newest (just h) (meet n σ (lower n h f) (lower n h g)))
  (λ { (ρ , b) → (λ { ((m , x) , y) → (m , y) , fst (ends (lower-val n ρ b h f y) (lower-val n ρ b h g y)) x })
               , λ { ((m , y) , x) → (m , snd (ends (lower-val n ρ b h f y) (lower-val n ρ b h g y)) x) , y } })
  (with-newest-exact n (just h) (meet n σ (lower n h f) (lower n h g)) (meet-exact n σ (lower n h f) (lower n h g)))
meet-top-exact n σ nothing (inr f) (inr g) = exact-⇔ (suc n) (with-newest nothing (meet n σ f g))
  (λ { (ρ , b) → (λ { ((m , x) , _) → (m , tt) , x }) , λ { ((m , _) , x) → (m , x) , tt } })
  (with-newest-exact n nothing (meet n σ f g) (meet-exact n σ f g))
meet-top-exact n σ nothing (inl p) (inr g) (ρ , b) =
  (λ { (m , e) → (m , tt) , snd (turn p b (val n ρ g)) (trans e (val-negated n ρ p g)) }) ,
  λ { ((m , _) , e) → m , trans (fst (turn p b (val n ρ g)) e) (sym (val-negated n ρ p g)) }
meet-top-exact n σ nothing (inr f) (inl q) (ρ , b) =
  (λ { (m , e) → (m , tt) , sym (snd (turn q b (val n ρ f)) (trans e (val-negated n ρ q f))) }) ,
  λ { ((m , _) , e) → m , trans (fst (turn q b (val n ρ f)) (sym e)) (sym (val-negated n ρ q f)) }
meet-top-exact n σ nothing (inl true)  (inl true)  (ρ , b) = (λ m → m , refl) , fst
meet-top-exact n σ nothing (inl false) (inl false) (ρ , b) = (λ m → m , refl) , fst
meet-top-exact n σ nothing (inl true)  (inl false) (ρ , b) (_ , e) = not-same b e
meet-top-exact n σ nothing (inl false) (inl true)  (ρ , b) (_ , e) = not-same b (sym e)

-- The equation of a constraint says what the constraint says.
sides-mean : (n : Nat) (ρ : Val n) (c : Atom n) → (val n ρ (fst (sides c)) ≡ val n ρ (snd (sides c))) ⇔ Sat n ρ c
sides-mean n ρ (x is b) = (λ e → e) , λ e → e
sides-mean n ρ (x ≐ y)  = (λ e → e) , λ e → e
sides-mean n ρ (x ≢ y)  = (λ e s → not-same (look n ρ y) (trans (sym e) s)) , other (look n ρ x) (look n ρ y)
  where
  other : (a b : Bool) → (a ≡ b → ⊥) → a ≡ not b
  other true  true  h = ⊥-elim (h refl)
  other true  false h = refl
  other false true  h = refl
  other false false h = ⊥-elim (h refl)

tell-exact : (n : Nat) (σ : Store n) (c : Atom n) → Exact n (tell n σ c) (λ ρ → In n ρ σ × Sat n ρ c)
tell-exact n σ c = exact-⇔ n (tell n σ c)
  (λ ρ → (λ { (m , e) → m , fst (sides-mean n ρ c) e }) , λ { (m , s) → m , snd (sides-mean n ρ c) s })
  (meet-exact n σ (fst (sides c)) (snd (sides c)))

tell-all-exact  : (n : Nat) (σ : Store n) (cs : Problem n) → Exact n (tell-all n σ cs) (λ ρ → In n ρ σ × All n ρ cs)
tell-rest-exact : (n : Nat) (r : Maybe (Store n)) (P : Val n → Set) (cs : Problem n) → Exact n r P → Exact n (tell-rest n r cs) (λ ρ → P ρ × All n ρ cs)
tell-all-exact n σ []       ρ = (λ m → m , tt) , fst
tell-all-exact n σ (c ∷ cs) = exact-⇔ n (tell-rest n (tell n σ c) cs)
  (λ ρ → (λ { ((m , s) , a) → m , s , a }) , λ { (m , s , a) → (m , s) , a })
  (tell-rest-exact n (tell n σ c) _ cs (tell-exact n σ c))
tell-rest-exact n nothing  P cs e ρ (p , _) = e ρ p
tell-rest-exact n (just τ) P cs e = exact-⇔ n (tell-all n τ cs)
  (λ ρ → (λ { (m , a) → fst (e ρ) m , a }) , λ { (p , a) → snd (e ρ) p , a })
  (tell-all-exact n τ cs)

start-all : (n : Nat) (ρ : Val n) → In n ρ (start n)
start-all zero    ρ       = tt
start-all (suc n) (ρ , b) = start-all n ρ , tt

solve-exact : (n : Nat) (cs : Problem n) → Exact n (solve n cs) (λ ρ → All n ρ cs)
solve-exact n cs = exact-⇔ n (solve n cs) (λ ρ → snd , λ a → start-all n ρ , a) (tell-all-exact n (start n) cs)

------------------------------------------------------------------------
-- Every contradiction in the fragment is found, because every store has a model.

model : (n : Nat) → Store n → Val n
model zero    σ              = tt
model (suc n) (σ , nothing)  = model n σ , false
model (suc n) (σ , just f)   = model n σ , val n (model n σ) f

model-in : (n : Nat) (σ : Store n) → In n (model n σ) σ
model-in zero    σ            = tt
model-in (suc n) (σ , nothing) = model-in n σ , tt
model-in (suc n) (σ , just f)  = model-in n σ , refl

found : (n : Nat) (r : Maybe (Store n)) {P : Val n → Set} → Exact n r P → ((ρ : Val n) → P ρ → ⊥) → r ≡ nothing
found n nothing  e no = refl
found n (just τ) e no = ⊥-elim (no (model n τ) (fst (e (model n τ)) (model-in n τ)))

-- For one update, and for a whole problem.
tell-finds : (n : Nat) (σ : Store n) (c : Atom n) → ((ρ : Val n) → In n ρ σ → Sat n ρ c → ⊥) → tell n σ c ≡ nothing
tell-finds n σ c no = found n (tell n σ c) (tell-exact n σ c) λ { ρ (m , s) → no ρ m s }

contradiction : (n : Nat) (cs : Problem n) → (solve n cs ≡ nothing) ⇔ ((ρ : Val n) → All n ρ cs → ⊥)
contradiction n cs = (λ e → subst (λ r → Exact n r (λ ρ → All n ρ cs)) e (solve-exact n cs)) , found n (solve n cs) (solve-exact n cs)
