{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10E, what can be said of any search with a budget. A `Provider` has one
-- result and one fixed reader for each budget. That is what CA8 proves of the
-- search, one budget at a time, and it says nothing of two budgets. Each premise
-- about two budgets is stated apart, with what follows from it. `Fuel` proves them
-- all for the search of Kics.Runtime; `Controls` shows that none can be left out.
module CA10E.Budgets where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime

≤-trans : (k m n : Nat) → k ≤ m → m ≤ n → k ≤ n
≤-trans zero    m       n       p q = tt
≤-trans (suc k) (suc m) (suc n) p q = ≤-trans k m n p q

------------------------------------------------------------------------
-- Lists that keep the order. `place` says where a position goes.

data Sub {A : Set} : List A → List A → Set where
  done : Sub [] []
  take : {x : A} {xs ys : List A} → Sub xs ys → Sub (x ∷ xs) (x ∷ ys)
  drop : {y : A} {xs ys : List A} → Sub xs ys → Sub xs (y ∷ ys)

place : {A : Set} {v : A} {xs ys : List A} → Sub xs ys → v ∈ xs → v ∈ ys
place (take s) (inl p) = inl p
place (take s) (inr x) = inr (place s x)
place (drop s) x       = inr (place s x)

index : {A : Set} {v : A} (xs : List A) → v ∈ xs → Nat
index (_ ∷ xs) (inl _) = zero
index (_ ∷ xs) (inr x) = suc (index xs x)

-- An earlier answer stays earlier, whichever values the two are.
KeepsOrder : {A : Set} {xs ys : List A} → Sub xs ys → A → A → Set
KeepsOrder {xs = xs} {ys} s v w =
  (x : v ∈ xs) (y : w ∈ xs) → suc (index xs x) ≤ index xs y → suc (index ys (place s x)) ≤ index ys (place s y)

-- The absurd clauses are written out: left to find them, Agda splits the two equations instead.
in-order : {A : Set} {v w : A} {xs ys : List A} (s : Sub xs ys) → KeepsOrder s v w
in-order done     = λ ()
in-order (take s) = λ { (inl p) (inl q) () ; (inr x) (inl q) () ; (inl p) (inr y) l → tt ; (inr x) (inr y) l → in-order s x y l }
in-order (drop s) = in-order s

none : {A : Set} (ys : List A) → Sub [] ys
none []       = done
none (y ∷ ys) = drop (none ys)

infixr 5 _⊕_
_⊕_ : {A : Set} {xs xs′ ys ys′ : List A} → Sub xs xs′ → Sub ys ys′ → Sub (xs ++ ys) (xs′ ++ ys′)
done   ⊕ t = t
take s ⊕ t = take (s ⊕ t)
drop s ⊕ t = drop (s ⊕ t)

either : {A B C D : Set} → (A → C) → (B → D) → A ⊎ B → C ⊎ D
either f g (inl a) = inl (f a)
either f g (inr b) = inr (g b)

-- In appended lists each side goes to its own side.
place-⊕ : {A : Set} {v : A} {xs xs′ ys ys′ : List A} (s : Sub xs xs′) (t : Sub ys ys′) (x : v ∈ (xs ++ ys))
        → ∈-++⁻ xs′ (place (s ⊕ t) x) ≡ either (place s) (place t) (∈-++⁻ xs x)
place-⊕ done t x = refl
place-⊕ (take s) t (inl p) = refl
place-⊕ (take {xs = xs} {ys = xs′} s) t (inr x) with ∈-++⁻ xs x | ∈-++⁻ xs′ (place (s ⊕ t) x) | place-⊕ s t x
... | inl a | _ | refl = refl
... | inr b | _ | refl = refl
place-⊕ {xs = xs} (drop {ys = xs′} s) t x with ∈-++⁻ xs x | ∈-++⁻ xs′ (place (s ⊕ t) x) | place-⊕ s t x
... | inl a | _ | refl = refl
... | inr b | _ | refl = refl

-- If every position is reached, nothing was dropped.
nothing-dropped : {A : Set} {xs ys : List A} (s : Sub xs ys)
                → ({v : A} (y : v ∈ ys) → Σ (v ∈ xs) λ x → place s x ≡ y) → xs ≡ ys
nothing-dropped done onto = refl
nothing-dropped (take {x = z} {xs} {ys} s) onto = cong (z ∷_) (nothing-dropped s λ y → tail y (onto (inr y)))
  where
  tail : {v : _} (y : v ∈ ys) → Σ (v ∈ (z ∷ xs)) (λ x → place (take {x = z} s) x ≡ inr y) → Σ (v ∈ xs) λ x → place s x ≡ y
  tail y (inl p , ())
  tail y (inr x , e) = x , cong (λ { (inl _) → y ; (inr m) → m }) e
nothing-dropped (drop s) onto with onto (inl refl)
... | _ , ()

------------------------------------------------------------------------
-- One budget at a time

record Provider {A : Set} (D : A → Set) : Set where
  field
    at       : Nat → Outcome A
    read     : (n : Nat) {v : A} → v ∈ answers (at n) → D v
    distinct : (n : Nat) {v : A} (x y : v ∈ answers (at n)) → read n x ≡ read n y → x ≡ y
    complete : (n : Nat) → Exhausted (status (at n)) → {v : A} (d : D v) → Σ (v ∈ answers (at n)) λ x → read n x ≡ d
open Provider public

------------------------------------------------------------------------
-- The premises about two budgets, and about some budget

module _ {A : Set} {D : A → Set} (P : Provider D) where

  Keeps : (n m : Nat) → ({v : A} → v ∈ answers (at P n) → v ∈ answers (at P m)) → Set
  Keeps n m f = {v : A} (x : v ∈ answers (at P n)) → read P m (f x) ≡ read P n x

  -- Every occurrence that was found is found with more budget.
  Nested : Set
  Nested = (n m : Nat) → n ≤ m → {v : A} (x : v ∈ answers (at P n)) → Σ (v ∈ answers (at P m)) λ y → read P m y ≡ read P n x

  -- The same, and the occurrences keep their order.
  Ordered : Set
  Ordered = (n m : Nat) → n ≤ m → Σ (Sub (answers (at P n)) (answers (at P m))) λ s → Keeps n m (place s)

  -- An exhausted result stays exhausted.
  Persistent : Set
  Persistent = (n m : Nat) → n ≤ m → Exhausted (status (at P n)) → Exhausted (status (at P m))

  -- Some budget is enough.
  Finishes : Set
  Finishes = Σ Nat λ n → Exhausted (status (at P n))

------------------------------------------------------------------------
-- What follows from the readers alone: there is at most one such map

module _ {A : Set} {D : A → Set} (P : Provider D) where

  only-one : (n m : Nat) (f g : {v : A} → v ∈ answers (at P n) → v ∈ answers (at P m))
           → Keeps P n m f → Keeps P n m g → {v : A} (x : v ∈ answers (at P n)) → f x ≡ g x
  only-one n m f g kf kg x = distinct P m (f x) (g x) (trans (kf x) (sym (kg x)))

  keeps-injective : (n m : Nat) (f : {v : A} → v ∈ answers (at P n) → v ∈ answers (at P m))
                  → Keeps P n m f → {v : A} (x y : v ∈ answers (at P n)) → f x ≡ f y → x ≡ y
  keeps-injective n m f k x y e = distinct P n x y (trans (sym (k x)) (trans (cong (read P m) e) (k y)))

  -- What follows from `Nested`
  module Extension (nested : Nested P) where

    extend : (n m : Nat) → n ≤ m → {v : A} → v ∈ answers (at P n) → v ∈ answers (at P m)
    extend n m p x = fst (nested n m p x)

    extend-reads : (n m : Nat) (p : n ≤ m) → Keeps P n m (extend n m p)
    extend-reads n m p x = snd (nested n m p x)

    extend-injective : (n m : Nat) (p : n ≤ m) {v : A} (x y : v ∈ answers (at P n)) → extend n m p x ≡ extend n m p y → x ≡ y
    extend-injective n m p = keeps-injective n m (extend n m p) (extend-reads n m p)

    -- For any proof of `n ≤ n`, so the choice of a proof never matters.
    extend-identity : (n : Nat) (p : n ≤ n) {v : A} (x : v ∈ answers (at P n)) → extend n n p x ≡ x
    extend-identity n p = only-one n n (extend n n p) (λ x → x) (extend-reads n n p) (λ _ → refl)

    extend-compose : (k m n : Nat) (p : k ≤ m) (q : m ≤ n) (r : k ≤ n) {v : A} (x : v ∈ answers (at P k))
                   → extend m n q (extend k m p x) ≡ extend k n r x
    extend-compose k m n p q r = only-one k n (λ x → extend m n q (extend k m p x)) (extend k n r)
      (λ x → trans (extend-reads m n q (extend k m p x)) (extend-reads k m p x)) (extend-reads k n r)

    -- After exhaustion the positions correspond, though nothing is said of the later status or order.
    settled : (n m : Nat) (p : n ≤ m) → Exhausted (status (at P n)) → {v : A} → v ∈ answers (at P n) ≅ v ∈ answers (at P m)
    settled n m p e = iso (extend n m p) back (λ x → extend-injective n m p _ x (forth (extend n m p x))) forth
      where
      back : {v : A} → v ∈ answers (at P m) → v ∈ answers (at P n)
      back y = fst (complete P n e (read P m y))
      forth : {v : A} (y : v ∈ answers (at P m)) → extend n m p (back y) ≡ y
      forth y = distinct P m _ y (trans (extend-reads n m p (back y)) (snd (complete P n e (read P m y))))

  ordered→nested : Ordered P → Nested P
  ordered→nested o n m p x = place (fst (o n m p)) x , snd (o n m p) x

  -- With the order kept, an exhausted list doesn't change any more.
  same-answers : Ordered P → (n m : Nat) → n ≤ m → Exhausted (status (at P n)) → answers (at P n) ≡ answers (at P m)
  same-answers o n m p e = nothing-dropped (fst (o n m p)) λ y → from bag y , to-from bag y
    where bag = Extension.settled (ordered→nested o) n m p e

  same-result : Ordered P → Persistent P → (n m : Nat) → n ≤ m → Exhausted (status (at P n)) → at P n ≡ at P m
  same-result o s n m p e = equal (same-answers o n m p e) (both-done (status (at P n)) (status (at P m)) e (s n m p e))
    where
    both-done : (p q : Status) → Exhausted p → Exhausted q → p ≡ q
    both-done exhausted exhausted _ _ = refl
    equal : {o o′ : Outcome A} → answers o ≡ answers o′ → status o ≡ status o′ → o ≡ o′
    equal refl refl = refl

------------------------------------------------------------------------
-- Another name for each derivation, the same at every budget

module _ {A : Set} {D E : A → Set} (P : Provider D) (name : (v : A) → D v ≅ E v) where

  renamed : Provider E
  renamed = record
    { at       = at P
    ; read     = λ n {v} x → to (name v) (read P n x)
    ; distinct = λ n {v} x y e → distinct P n x y (trans (sym (from-to (name v) _)) (trans (cong (from (name v)) e) (from-to (name v) _)))
    ; complete = λ n e {v} d → let x , r = complete P n e (from (name v) d) in x , trans (cong (to (name v)) r) (to-from (name v) d)
    }

  renamed-ordered : Ordered P → Ordered renamed
  renamed-ordered o n m p = fst (o n m p) , λ {v} x → cong (to (name v)) (snd (o n m p) x)

  renamed-nested : Nested P → Nested renamed
  renamed-nested e n m p {v} x = fst (e n m p x) , cong (to (name v)) (snd (e n m p x))
