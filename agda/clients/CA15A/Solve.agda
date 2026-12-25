{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA15A, the solver: translate, solve with CA13H's store, read the store out, and
-- turn each valuation into a row. It draws nothing and has no fuel. Its list is CA14C's
-- list of models, so it meets both of CA14C's obligations.
module CA15A.Solve where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime hiding (every)
open import CA14C.Program
open import CA14C.Paths
open import CA14C.Contract hiding (Exact)
open import CA13H.Language using (Val; All; _⇔_)
open import CA13H.Store using (Store; Form; In; Defined; solve; solve-exact; Exact)
open import CA13H.Brute using (every; both-bits; sift; put; brute)
open import CA13H.Enumerate using (listed?; same-list)
open import CA15A.Translate

private variable
  A B C : Set

store : (n : Nat) → Guards n → Maybe (Store n)
store n gs = by (problem n gs)
  where
  by : Maybe _ → Maybe (Store n)
  by nothing   = nothing
  by (just cs) = solve n cs

by-store : Solver
by-store n gs = map (row n) (listed? n (store n gs))

------------------------------------------------------------------------
-- 1. The two orders are one. CA13H lets the newest unknown vary fastest, and CA14C the
-- last bit drawn.

private
  appended : {xs xs′ ys ys′ : List A} → xs ≡ xs′ → ys ≡ ys′ → xs ++ ys ≡ xs′ ++ ys′
  appended refl refl = refl

  ++-assoc : (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
  ++-assoc []       ys zs = refl
  ++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

  map-++ : (f : A → B) (xs ys : List A) → map f (xs ++ ys) ≡ map f xs ++ map f ys
  map-++ f []       ys = refl
  map-++ f (x ∷ xs) ys = cong (f x ∷_) (map-++ f xs ys)

  map-map : (g : B → C) (f : A → B) (xs : List A) → map g (map f xs) ≡ map (λ x → g (f x)) xs
  map-map g f []       = refl
  map-map g f (x ∷ xs) = cong (g (f x) ∷_) (map-map g f xs)

  map-cong : (f g : A → B) → ((x : A) → f x ≡ g x) → (xs : List A) → map f xs ≡ map g xs
  map-cong f g e []       = refl
  map-cong f g e (x ∷ xs) = trans (cong (_∷ map f xs) (e x)) (cong (g x ∷_) (map-cong f g e xs))

  each-++ : (f : A → List B) (xs ys : List A) → each (xs ++ ys) f ≡ each xs f ++ each ys f
  each-++ f []       ys = refl
  each-++ f (x ∷ xs) ys = trans (cong (f x ++_) (each-++ f xs ys)) (sym (++-assoc (f x) (each xs f) (each ys f)))

  -- Adding the oldest unknown and adding the newest don't disturb each other.
  past : (n : Nat) (b : Bool) (xs : List (Val n)) → each (map (with-oldest n b) xs) both-bits ≡ map (with-oldest (suc n) b) (each xs both-bits)
  past n b []       = refl
  past n b (ρ ∷ xs) = cong (λ ys → (with-oldest n b ρ , false) ∷ (with-oldest n b ρ , true) ∷ ys) (past n b xs)

  by-oldest : (n : Nat) → every (suc n) ≡ map (with-oldest n false) (every n) ++ map (with-oldest n true) (every n)
  by-oldest zero    = refl
  by-oldest (suc n) = trans (cong (λ xs → each xs both-bits) (by-oldest n)) (trans
    (each-++ both-bits (map (with-oldest n false) (every n)) _)
    (appended (past n false (every n)) (past n true (every n))))

same-rows : (n : Nat) → map (row n) (every n) ≡ rows n
same-rows zero    = refl
same-rows (suc n) = trans (cong (map (row (suc n))) (by-oldest n)) (trans (map-++ (row (suc n)) (map (with-oldest n false) (every n)) _)
  (appended (side false) (side true)))
  where
  side : (b : Bool) → map (row (suc n)) (map (with-oldest n b) (every n)) ≡ map (b ,_) (rows n)
  side b = trans (map-map (row (suc n)) (with-oldest n b) (every n)) (trans
    (map-cong _ (λ ρ → b , row n ρ) (row-oldest n b) (every n))
    (trans (sym (map-map (b ,_) (row n) (every n))) (cong (map (b ,_)) (same-rows n))))

------------------------------------------------------------------------
-- 2. So the lists are one

private
  sift-select : (P Q : A → Bool) → ((x : A) → P x ≡ Q x) → (xs : List A) → sift P xs ≡ select Q xs
  sift-select P Q e []       = refl
  sift-select P Q e (x ∷ xs) = trans (cong (λ ys → put (P x) x ys) (sift-select P Q e xs))
    (trans (cong (λ b → put b x (select Q xs)) (e x)) (one-way (Q x)))
    where
    one-way : (b : Bool) → put b x (select Q xs) ≡ keep-if b x (select Q xs)
    one-way true  = refl
    one-way false = refl

  nothing-kept : (P : A → Bool) → ((x : A) → false ≡ P x) → (xs : List A) → [] ≡ select P xs
  nothing-kept P e []       = refl
  nothing-kept P e (x ∷ xs) = trans (nothing-kept P e xs) (cong (λ b → keep-if b x (select P xs)) (e x))

  select-map : (P : B → Bool) (f : A → B) (xs : List A) → map f (select (λ x → P (f x)) xs) ≡ select P (map f xs)
  select-map P f []       = refl
  select-map P f (x ∷ xs) with P (f x)
  ... | true  = cong (f x ∷_) (select-map P f xs)
  ... | false = select-map P f xs

read-out : (n : Nat) (gs : Guards n) → listed? n (store n gs) ≡ select (λ ρ → satisfies n gs (row n ρ)) (every n)
read-out n gs with problem n gs | problem-right n gs
... | nothing | e = nothing-kept _ e (every n)
... | just cs | e = trans (same-list n cs) (sift-select _ _ e (every n))

in-order : InOrder by-store
in-order n gs = trans (cong (map (row n)) (read-out n gs)) (trans (select-map (satisfies n gs) (row n) (every n)) (cong (select (satisfies n gs)) (same-rows n)))

rows-exact : CA14C.Contract.Exact by-store
rows-exact = in-order→exact by-store in-order

------------------------------------------------------------------------
-- 3. The successful paths and the store's valuations, by two inverse maps

Member : (n : Nat) → Maybe (Store n) → Val n → Set
Member n nothing  ρ = ⊥
Member n (just σ) ρ = In n ρ σ

store-means : (n : Nat) (gs : Guards n) (ρ : Val n) → Member n (store n gs) ρ ⇔ Sat n (row n ρ) gs
store-means n gs ρ with problem n gs | same-meaning n gs ρ
... | nothing | (_ , g) = (λ ()) , g
... | just cs | (f , g) = by (solve n cs) (solve-exact n cs)
  where
  by : (r : Maybe (Store n)) → Exact n r (λ ρ → All n ρ cs) → Member n r ρ ⇔ Sat n (row n ρ) gs
  by nothing  e = (λ ()) , λ s → e ρ (g s)
  by (just σ) e = (λ m → f (fst (e ρ) m)) , λ s → snd (e ρ) (g s)

private
  pair-same : {P : Set} {Q : Set} {p p′ : P} {q q′ : Q} → p ≡ p′ → q ≡ q′ → (p , q) ≡ (p′ , q′)
  pair-same refl refl = refl

  in-unique : (n : Nat) (σ : Store n) (ρ : Val n) (p q : In n ρ σ) → p ≡ q
  in-unique zero    σ       ρ       p       q       = refl
  in-unique (suc n) (σ , d) (ρ , b) (p , x) (q , y) = pair-same (in-unique n σ ρ p q) (defined d x y)
    where
    defined : (d : Maybe (Form n)) (x y : Defined n ρ b d) → x ≡ y
    defined nothing  x y = refl
    defined (just f) x y = unique _≟ᵇ_ x y

member-unique : (n : Nat) (r : Maybe (Store n)) (ρ : Val n) (p q : Member n r ρ) → p ≡ q
member-unique n nothing  ρ ()
member-unique n (just σ) ρ = in-unique n σ ρ

module _ (n : Nat) (δ : Decisions) (ks : Keys n) (d : Distinct n ks) (u : Undecided n δ ks) (gs : Guards n) where

  -- A path that returns the row is a proof that the store admits its valuation.
  path≅member : (ρ : Val n) → Derivation δ (program n ks gs λ β → β) (row n ρ) ≅ Member n (store n gs) ρ
  path≅member ρ = row-paths n δ ks d u gs (row n ρ) ∘≅ iso (snd (store-means n gs ρ)) (fst (store-means n gs ρ))
    (λ s → Sat-unique n (row n ρ) gs _ s) (λ m → member-unique n (store n gs) ρ _ m)

  -- And a position in the list that the solver gives
  path≅position : (β : Bits n) → Derivation δ (program n ks gs λ β → β) β ≅ β ∈ by-store n gs
  path≅position β = row-paths n δ ks d u gs β ∘≅ iso (from (rows-exact n gs β)) (to (rows-exact n gs β)) (to-from (rows-exact n gs β)) (from-to (rows-exact n gs β))

  -- All paths together
  paths≅positions : Σ (Bits n) (Derivation δ (program n ks gs λ β → β)) ≅ Σ (Bits n) λ β → β ∈ by-store n gs
  paths≅positions = Σ≅ path≅position
