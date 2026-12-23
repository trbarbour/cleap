{-# OPTIONS --safe --cubical-compatible #-}

-- Lists as bags: an answer counts once for each POSITION it has. Every lemma is
-- a one-to-one correspondence and not just a pair of maps, since two maps would
-- also relate a list that has lost a repeated answer.
module Kics.Bag where

open import Kics.Base

sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

subst : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
subst P refl p = p

infix 1 _≅_
record _≅_ (A B : Set) : Set where
  constructor iso
  field
    to      : A → B
    from    : B → A
    from-to : (a : A) → from (to a) ≡ a
    to-from : (b : B) → to (from b) ≡ b
open _≅_ public

id≅ : {A : Set} → A ≅ A
id≅ = iso (λ a → a) (λ a → a) (λ _ → refl) (λ _ → refl)

infixr 2 _∘≅_
_∘≅_ : {A B C : Set} → A ≅ B → B ≅ C → A ≅ C
f ∘≅ g = iso (λ a → to g (to f a)) (λ c → from f (from g c))
  (λ a → trans (cong (from f) (from-to g (to f a))) (from-to f a))
  (λ c → trans (cong (to g) (to-from f (from g c))) (to-from g c))

infixr 3 _⊎≅_
_⊎≅_ : {A B C D : Set} → A ≅ C → B ≅ D → A ⊎ B ≅ C ⊎ D
f ⊎≅ g = iso
  (λ { (inl a) → inl (to f a) ; (inr b) → inr (to g b) })
  (λ { (inl c) → inl (from f c) ; (inr d) → inr (from g d) })
  (λ { (inl a) → cong inl (from-to f a) ; (inr b) → cong inr (from-to g b) })
  (λ { (inl c) → cong inl (to-from f c) ; (inr d) → cong inr (to-from g d) })

Σ≅ : {A : Set} {B C : A → Set} → ((a : A) → B a ≅ C a) → Σ A B ≅ Σ A C
Σ≅ f = iso
  (λ { (a , b) → a , to (f a) b })
  (λ { (a , c) → a , from (f a) c })
  (λ { (a , b) → cong (a ,_) (from-to (f a) b) })
  (λ { (a , c) → cong (a ,_) (to-from (f a) c) })

×≅ : {A B C D : Set} → A ≅ C → B ≅ D → A × B ≅ C × D
×≅ f g = iso
  (λ { (a , b) → to f a , to g b })
  (λ { (c , d) → from f c , from g d })
  (λ { (a , b) → both (from-to f a) (from-to g b) })
  (λ { (c , d) → both (to-from f c) (to-from g d) })
  where
  both : {A B : Set} {a a′ : A} {b b′ : B} → a ≡ a′ → b ≡ b′ → (a , b) ≡ (a′ , b′)
  both refl refl = refl

------------------------------------------------------------------------
-- Positions in appended and mapped lists

∈-++⁺ : {A : Set} {v : A} (xs : List A) {ys : List A} → (v ∈ xs) ⊎ (v ∈ ys) → v ∈ (xs ++ ys)
∈-++⁺ xs (inl l) = ∈-++ˡ xs l
∈-++⁺ xs (inr r) = ∈-++ʳ xs r

∈-++ : {A : Set} {v : A} (xs : List A) {ys : List A} → v ∈ (xs ++ ys) ≅ (v ∈ xs) ⊎ (v ∈ ys)
∈-++ xs = iso (∈-++⁻ xs) (∈-++⁺ xs) (back xs) (forth xs)
  where
  back : {A : Set} {v : A} (xs : List A) {ys : List A} (m : v ∈ (xs ++ ys)) → ∈-++⁺ xs (∈-++⁻ xs m) ≡ m
  back []       m       = refl
  back (x ∷ xs) (inl p) = refl
  back (x ∷ xs) (inr m) with ∈-++⁻ xs m | back xs m
  ... | inl l | refl = refl
  ... | inr r | refl = refl
  forth : {A : Set} {v : A} (xs : List A) {ys : List A} (m : (v ∈ xs) ⊎ (v ∈ ys)) → ∈-++⁻ xs (∈-++⁺ xs m) ≡ m
  forth []       (inr r)       = refl
  forth (x ∷ xs) (inl (inl p)) = refl
  forth (x ∷ xs) {ys} (inl (inr l)) with ∈-++⁻ xs {ys} (∈-++ˡ xs l) | forth xs {ys} (inl l)
  ... | _ | refl = refl
  forth (x ∷ xs) {ys} (inr r)  with ∈-++⁻ xs {ys} (∈-++ʳ xs r) | forth xs {ys} (inr r)
  ... | _ | refl = refl

-- `each xs f`: the answers of `f x` for each `x` in the bag `xs`.
each : {A B : Set} → List A → (A → List B) → List B
each []       f = []
each (x ∷ xs) f = f x ++ each xs f

∈-each : {A B : Set} {v : B} (xs : List A) (f : A → List B)
       → v ∈ each xs f ≅ Σ A λ x → (x ∈ xs) × (v ∈ f x)
∈-each []       f = iso (λ ()) (λ { (_ , () , _) }) (λ ()) (λ { (_ , () , _) })
∈-each (x ∷ xs) f = ∈-++ (f x) ∘≅ (id≅ ⊎≅ ∈-each xs f) ∘≅ iso
  (λ { (inl m) → x , inl refl , m ; (inr (y , n , m)) → y , inr n , m })
  (λ { (y , inl refl , m) → inl m ; (y , inr n , m) → inr (y , n , m) })
  (λ { (inl m) → refl ; (inr (y , n , m)) → refl })
  (λ { (y , inl refl , m) → refl ; (y , inr n , m) → refl })

------------------------------------------------------------------------
-- Tests of equality, and keeping an answer only when one succeeds

data Dec (A : Set) : Set where
  yes : A → Dec A
  no  : (A → ⊥) → Dec A

Discrete : Set → Set
Discrete A = (x y : A) → Dec (x ≡ y)

-- Hedberg: where equality can be decided, there is one proof of each equation.
unique : {A : Set} → Discrete A → {x y : A} (p q : x ≡ y) → p ≡ q
unique {A} _≟_ {x} p q = trans (sym (undo p)) (trans (cong (λ r → trans (sym (canon refl)) r) (same p q)) (undo q))
  where
  canon : {y : A} → x ≡ y → x ≡ y
  canon {y} p with x ≟ y
  ... | yes q = q
  ... | no ¬q = ⊥-elim (¬q p)
  same : {y : A} (p q : x ≡ y) → canon p ≡ canon q
  same {y} p q with x ≟ y
  ... | yes r = refl
  ... | no ¬r = ⊥-elim (¬r p)
  cancel : {y : A} (r : x ≡ y) → trans (sym r) r ≡ refl
  cancel refl = refl
  undo : {y : A} (p : x ≡ y) → trans (sym (canon refl)) (canon p) ≡ p
  undo refl = cancel (canon refl)

_≟_ : Discrete Nat
zero  ≟ zero  = yes refl
zero  ≟ suc n = no λ e → subst (λ { zero → ⊤ ; (suc _) → ⊥ }) e tt
suc m ≟ zero  = no λ e → subst (λ { zero → ⊥ ; (suc _) → ⊤ }) e tt
suc m ≟ suc n with m ≟ n
... | yes e = yes (cong suc e)
... | no ¬e = no λ e → ¬e (cong (λ { zero → zero ; (suc k) → k }) e)

keep : {A B : Set} → Dec A → B → List B
keep (yes _) b = b ∷ []
keep (no _)  b = []

∈-keep : {A B : Set} {v b : B} (d : Dec A) → ((p q : A) → p ≡ q) → v ∈ keep d b ≅ A × (b ≡ v)
∈-keep (yes a) u = iso (λ { (inl p) → a , p }) (λ { (_ , p) → inl p })
  (λ { (inl p) → refl }) (λ { (a′ , p) → cong (_, p) (u a a′) })
∈-keep (no ¬a) u = iso (λ ()) (λ { (a , _) → ¬a a }) (λ ()) (λ { (a , _) → ⊥-elim (¬a a) })

one : {A : Set} → A → List A
one a = a ∷ []

∈-one : {A : Set} {a v : A} → v ∈ one a ≅ (a ≡ v)
∈-one = iso (λ { (inl p) → p }) inl (λ { (inl p) → refl }) (λ _ → refl)
