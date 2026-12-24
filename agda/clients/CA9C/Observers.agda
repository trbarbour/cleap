{-# OPTIONS --safe --cubical-compatible #-}

-- What an observer of a finished search can forget (step CA9C, section 4). A score in
-- a monoid is a fold of the list of answers. Two relations on lists say what else may
-- be forgotten: the order, and then also how often. No quotient type is needed.
module CA9C.Observers where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Link.Follow
open import Meaning.Approximation using (Prop)
open import Meaning.Demand using (Ty; Exp; ∅; Val)
open import Meaning.Answers using (results; results≅)
open import CA9C.Partial using (True)
open import CA9C.Pairs

record Monoid (M : Set) : Set where
  constructor monoid
  infixr 6 _·_
  field
    unit  : M
    _·_   : M → M → M
    assoc : (x y z : M) → (x · y) · z ≡ x · (y · z)
    unitˡ : (x : M) → unit · x ≡ x
    unitʳ : (x : M) → x · unit ≡ x

Commutative Idempotent : {M : Set} → Monoid M → Set
Commutative {M} m = (x y : M) → Monoid._·_ m x y ≡ Monoid._·_ m y x
Idempotent  {M} m = (x : M) → Monoid._·_ m x x ≡ x

------------------------------------------------------------------------
-- Lists: scores of single answers extend in one way to a score that respects the
-- empty list and concatenation

module _ {A M : Set} (m : Monoid M) (f : A → M) where
  open Monoid m

  fold : List A → M
  fold []       = unit
  fold (x ∷ xs) = f x · fold xs

  fold-one : (x : A) → fold (one x) ≡ f x
  fold-one x = unitʳ (f x)

  fold-++ : (xs ys : List A) → fold (xs ++ ys) ≡ fold xs · fold ys
  fold-++ []       ys = sym (unitˡ (fold ys))
  fold-++ (x ∷ xs) ys = trans (cong (f x ·_) (fold-++ xs ys)) (sym (assoc (f x) (fold xs) (fold ys)))

  fold-unique : (h : List A → M) → h [] ≡ unit → ((x : A) → h (one x) ≡ f x) → ((xs ys : List A) → h (xs ++ ys) ≡ h xs · h ys)
              → (xs : List A) → h xs ≡ fold xs
  fold-unique h e s c []       = e
  fold-unique h e s c (x ∷ xs) = trans (c (one x) xs) (trans (cong (_· h xs) (s x)) (cong (f x ·_) (fold-unique h e s c xs)))

------------------------------------------------------------------------
-- `xs ∼[ false ] ys`: the same bag. `xs ∼[ true ] ys`: a repeated answer may also be
-- dropped or added, so the same finite set.

infix 4 _∼[_]_
data _∼[_]_ {A : Set} : List A → Bool → List A → Set where
  same  : ∀ {d xs} → xs ∼[ d ] xs
  skip  : ∀ {d x xs ys} → xs ∼[ d ] ys → (x ∷ xs) ∼[ d ] (x ∷ ys)
  swap  : ∀ {d x y xs} → (x ∷ y ∷ xs) ∼[ d ] (y ∷ x ∷ xs)
  drop  : ∀ {d x xs} → True d → (x ∷ x ∷ xs) ∼[ d ] (x ∷ xs)
  back  : ∀ {d xs ys} → xs ∼[ d ] ys → ys ∼[ d ] xs
  _then_ : ∀ {d xs ys zs} → xs ∼[ d ] ys → ys ∼[ d ] zs → xs ∼[ d ] zs

-- A bag has a set.
as-set : {A : Set} {xs ys : List A} → xs ∼[ false ] ys → xs ∼[ true ] ys
as-set same       = same
as-set (skip p)   = skip (as-set p)
as-set swap       = swap
as-set (drop ())
as-set (back p)   = back (as-set p)
as-set (p then q) = as-set p then as-set q

module _ {A M : Set} (m : Monoid M) (f : A → M) (comm : Commutative m) where
  open Monoid m

  -- Commutativity for the order, and idempotence only where answers may be dropped.
  fold-respects : {d : Bool} → (True d → Idempotent m) → {xs ys : List A} → xs ∼[ d ] ys → fold m f xs ≡ fold m f ys
  fold-respects idem same = refl
  fold-respects idem (skip {x = x} p) = cong (f x ·_) (fold-respects idem p)
  fold-respects idem (swap {x = x} {y} {xs}) =
    trans (sym (assoc (f x) (f y) (fold m f xs))) (trans (cong (_· fold m f xs) (comm (f x) (f y))) (assoc (f y) (f x) (fold m f xs)))
  fold-respects idem (drop {x = x} {xs} t) = trans (sym (assoc (f x) (f x) (fold m f xs))) (cong (_· fold m f xs) (idem t (f x)))
  fold-respects idem (back p) = sym (fold-respects idem p)
  fold-respects idem (p then q) = trans (fold-respects idem p) (fold-respects idem q)

  bag-score : {xs ys : List A} → xs ∼[ false ] ys → fold m f xs ≡ fold m f ys
  bag-score = fold-respects λ ()

  set-score : Idempotent m → {xs ys : List A} → xs ∼[ true ] ys → fold m f xs ≡ fold m f ys
  set-score idem = fold-respects λ _ → idem

------------------------------------------------------------------------
-- The bag relation is what CA2 to CA4 mean by a correspondence of answers: for every
-- value, its positions on both sides are in one-to-one correspondence. Neither way
-- needs a test of equality.

private
  exchange : {A B C : Set} → A ⊎ (B ⊎ C) ≅ B ⊎ (A ⊎ C)
  exchange = iso over over (λ { (inl a) → refl ; (inr (inl b)) → refl ; (inr (inr c)) → refl })
                           (λ { (inl a) → refl ; (inr (inl b)) → refl ; (inr (inr c)) → refl })
    where
    over : {A B C : Set} → A ⊎ (B ⊎ C) → B ⊎ (A ⊎ C)
    over (inl a)       = inr (inl a)
    over (inr (inl b)) = inl b
    over (inr (inr c)) = inr (inr c)

  turned : {A B : Set} → A ≅ B → B ≅ A
  turned f = iso (from f) (to f) (to-from f) (from-to f)

  inl≢inr : {A B C : Set} {a : A} {b : B} → _≡_ {A = A ⊎ B} (inl a) (inr b) → C
  inl≢inr e = ⊥-elim (subst (λ { (inl _) → ⊤ ; (inr _) → ⊥ }) e tt)

  inr-injective : {A B : Set} {b c : B} → _≡_ {A = A ⊎ B} (inr b) (inr c) → b ≡ c
  inr-injective {b = b} = cong λ { (inl _) → b ; (inr x) → x }

positions≅ : {A : Set} {xs ys : List A} → xs ∼[ false ] ys → (v : A) → v ∈ xs ≅ v ∈ ys
positions≅ same       v = id≅
positions≅ (skip p)   v = id≅ ⊎≅ positions≅ p v
positions≅ swap       v = exchange
positions≅ (drop ())
positions≅ (back p)   v = turned (positions≅ p v)
positions≅ (p then q) v = positions≅ p v ∘≅ positions≅ q v

private
  -- An answer can be brought to the front, and its position goes with it.
  bring : {A : Set} {x : A} (ys : List A) (m : x ∈ ys) → Σ (List A) λ r → Σ (ys ∼[ false ] (x ∷ r)) λ p → to (positions≅ p x) m ≡ inl refl
  bring (y ∷ ys) (inl refl) = ys , same , refl
  bring (y ∷ ys) (inr m) with bring ys m
  ... | r , p , e = y ∷ r , (skip p then swap) , cong (λ z → to exchange (inr z)) e

  -- Two bags without their common front.
  module Rest {A : Set} {x : A} {B C : A → Set} (g : (v : A) → (x ≡ v) ⊎ B v ≅ (x ≡ v) ⊎ C v) (h : to (g x) (inl refl) ≡ inl refl) where
    front : {v : A} (e : x ≡ v) → to (g v) (inl e) ≡ inl e
    front refl = h
    front′ : {v : A} (e : x ≡ v) → from (g v) (inl e) ≡ inl e
    front′ {v} e = trans (cong (from (g v)) (sym (front e))) (from-to (g v) (inl e))

    down : (v : A) (b : B v) → Σ (C v) λ c → to (g v) (inr b) ≡ inr c
    down v b = go (to (g v) (inr b)) refl
      where
      go : (s : (x ≡ v) ⊎ C v) → to (g v) (inr b) ≡ s → Σ (C v) λ c → to (g v) (inr b) ≡ inr c
      go (inr c) e = c , e
      go (inl p) e = inl≢inr (trans (sym (front′ p)) (trans (cong (from (g v)) (sym e)) (from-to (g v) (inr b))))
    up : (v : A) (c : C v) → Σ (B v) λ b → from (g v) (inr c) ≡ inr b
    up v c = go (from (g v) (inr c)) refl
      where
      go : (s : (x ≡ v) ⊎ B v) → from (g v) (inr c) ≡ s → Σ (B v) λ b → from (g v) (inr c) ≡ inr b
      go (inr b) e = b , e
      go (inl p) e = inl≢inr (trans (sym (front p)) (trans (cong (to (g v)) (sym e)) (to-from (g v) (inr c))))

    rest≅ : (v : A) → B v ≅ C v
    rest≅ v = iso (λ b → fst (down v b)) (λ c → fst (up v c))
      (λ b → let c , e = down v b ; b′ , e′ = up v c in inr-injective (trans (sym e′) (trans (cong (from (g v)) (sym e)) (from-to (g v) (inr b)))))
      (λ c → let b , e = up v c ; c′ , e′ = down v b in inr-injective (trans (sym e′) (trans (cong (to (g v)) (sym e)) (to-from (g v) (inr c)))))

from-positions : {A : Set} (xs ys : List A) → ((v : A) → v ∈ xs ≅ v ∈ ys) → xs ∼[ false ] ys
from-positions []       []       f = same
from-positions []       (y ∷ ys) f = ⊥-elim (from (f y) (inl refl))
from-positions (x ∷ xs) ys       f with bring ys (to (f x) (inl refl))
... | r , p , e = skip (from-positions xs r (Rest.rest≅ (λ v → f v ∘≅ positions≅ p v) e)) then back p

-- As sets: the same values occur. Their positions no longer correspond.
members : {A : Set} {d : Bool} {xs ys : List A} → xs ∼[ d ] ys → (v : A) → (v ∈ xs → v ∈ ys) × (v ∈ ys → v ∈ xs)
members same       v = (λ m → m) , (λ m → m)
members (skip p)   v = (λ { (inl e) → inl e ; (inr m) → inr (fst (members p v) m) }) , (λ { (inl e) → inl e ; (inr m) → inr (snd (members p v) m) })
members swap       v = to exchange , to exchange
members (drop _)   v = (λ { (inl e) → inl e ; (inr m) → m }) , inr
members (back p)   v = snd (members p v) , fst (members p v)
members (p then q) v = fst (members q v) ∘ fst (members p v) , snd (members p v) ∘ snd (members q v)

------------------------------------------------------------------------
-- Finished searches. Their answers are exact, so corresponding derivations give the
-- same bag, and no commutative score can tell the two apart.

all-answers : {A : Set} → Tree A → List A
all-answers t = fst (runAll t)

same-bag : {A : Set} (t u : Tree A) → ((v : A) → Derivation [] t v ≅ Derivation [] u v) → all-answers t ∼[ false ] all-answers u
same-bag t u f = from-positions _ _ λ v → snd (runAll t) ∘≅ f v ∘≅ turned (snd (runAll u))

-- A pair computed in either order, for any two trees, also when they share choices.
order-forgotten : {A B M : Set} → ({x y : A} → Prop (x ≡ y)) → ({x y : B} → Prop (x ≡ y)) → (t : Tree A) (u : Tree B)
                → (m : Monoid M) → Commutative m → (f : A × B → M)
                → fold m f (all-answers (both-of t u)) ≡ fold m f (all-answers (both-of′ t u))
order-forgotten uᴬ uᴮ t u m comm f = bag-score m f comm (same-bag (both-of t u) (both-of′ t u) λ { (v , w) →
  fst (joint-order uᴬ uᴮ (pair-prop uᴬ uᴮ) (pair-prop uᴬ uᴮ) (joint-both t u v w) (joint-both′ t u v w) []) })

-- And the answers of the source, for a program with CA4B's correspondence.
source-score : {τ : Ty} {M : Set} (e : Exp ∅ τ) (t : Tree (Val τ)) → ((v : Val τ) → Meaning.Demand._yields_ e v ≅ Derivation [] t v)
             → (m : Monoid M) → Commutative m → (f : Val τ → M) → fold m f (results e) ≡ fold m f (all-answers t)
source-score e t agrees m comm f = bag-score m f comm (from-positions _ _ λ v → results≅ e v ∘≅ agrees v ∘≅ turned (snd (runAll t)))

------------------------------------------------------------------------
-- Three observers

listing : {A : Set} → Monoid (List A)
listing = monoid [] _++_ assoc (λ _ → refl) unitʳ
  where
  assoc : {A : Set} (x y z : List A) → ((x ++ y) ++ z) ≡ (x ++ (y ++ z))
  assoc []      y z = refl
  assoc (a ∷ x) y z = cong (a ∷_) (assoc x y z)
  unitʳ : {A : Set} (x : List A) → (x ++ []) ≡ x
  unitʳ []      = refl
  unitʳ (a ∷ x) = cong (a ∷_) (unitʳ x)

private
  +-assoc : (x y z : Nat) → (x + y) + z ≡ x + (y + z)
  +-assoc zero    y z = refl
  +-assoc (suc x) y z = cong suc (+-assoc x y z)
  +-zero : (x : Nat) → x + 0 ≡ x
  +-zero zero    = refl
  +-zero (suc x) = cong suc (+-zero x)
  +-suc : (x y : Nat) → x + suc y ≡ suc (x + y)
  +-suc zero    y = refl
  +-suc (suc x) y = cong suc (+-suc x y)

adding : Monoid Nat
adding = monoid 0 _+_ +-assoc (λ _ → refl) +-zero

adding-comm : Commutative adding
adding-comm zero    y = sym (+-zero y)
adding-comm (suc x) y = trans (cong suc (adding-comm x y)) (sym (+-suc y x))

either : Monoid Bool
either = monoid false _||_ (λ { true _ _ → refl ; false _ _ → refl }) (λ _ → refl) (λ { true → refl ; false → refl })

either-comm : Commutative either
either-comm true  true  = refl
either-comm true  false = refl
either-comm false true  = refl
either-comm false false = refl

either-idem : Idempotent either
either-idem true  = refl
either-idem false = refl

-- `how-many` and `any-at-all` ask nothing of the answers. To ask for ONE value takes
-- a test of equality, and only there is `Discrete` needed.
in-order : {A : Set} → List A → List A
in-order = fold listing one
how-many : {A : Set} → List A → Nat
how-many = fold adding λ _ → 1
any-at-all : {A : Set} → List A → Bool
any-at-all = fold either λ _ → true

is : {A : Set} → Discrete A → A → A → Bool
is _≟_ v w with v ≟ w
... | yes _ = true
... | no _  = false
holds-value : {A : Set} → Discrete A → A → List A → Bool
holds-value d v = fold either (is d v)

-- Two lists in another order: only the listing sees it.
_ : in-order (0 ∷ 1 ∷ []) ≡ 0 ∷ 1 ∷ []
_ = refl
_ : in-order (1 ∷ 0 ∷ []) ≡ 1 ∷ 0 ∷ []
_ = refl
reordered : (0 ∷ 1 ∷ []) ∼[ false ] (1 ∷ 0 ∷ [])
reordered = swap
_ : how-many (0 ∷ 1 ∷ []) ≡ how-many (1 ∷ 0 ∷ [])
_ = bag-score adding (λ _ → 1) adding-comm reordered

-- One answer twice: the count sees that, and membership doesn't.
_ : how-many (0 ∷ 0 ∷ []) ≡ 2
_ = refl
_ : how-many (0 ∷ []) ≡ 1
_ = refl
repeated : (0 ∷ 0 ∷ []) ∼[ true ] (0 ∷ [])
repeated = drop tt
_ : holds-value _≟_ 0 (0 ∷ 0 ∷ []) ≡ holds-value _≟_ 0 (0 ∷ [])
_ = set-score either (is _≟_ 0) either-comm either-idem repeated

-- The last one lost: membership sees it, and mere success doesn't if there are others.
_ : holds-value _≟_ 0 (0 ∷ 1 ∷ []) ≡ true
_ = refl
_ : holds-value _≟_ 0 (1 ∷ []) ≡ false
_ = refl
_ : any-at-all (0 ∷ 1 ∷ []) ≡ any-at-all (1 ∷ [])
_ = refl

------------------------------------------------------------------------
-- Nothing brings back what was forgotten. A map that can't tell reordered lists
-- apart gives one list for both, and one that can't tell a repetition gives one bag.

no-order : (r : List Nat → List Nat) → ({xs ys : List Nat} → xs ∼[ false ] ys → r xs ≡ r ys) → ((xs : List Nat) → r xs ≡ xs) → ⊥
no-order r respects undo = subst (λ { (zero ∷ _) → ⊤ ; _ → ⊥ }) (trans (sym (undo (0 ∷ 1 ∷ []))) (trans (respects reordered) (undo (1 ∷ 0 ∷ [])))) tt

no-multiplicity : (r : List Nat → List Nat) → ({xs ys : List Nat} → xs ∼[ true ] ys → r xs ≡ r ys) → ((xs : List Nat) → r xs ∼[ false ] xs) → ⊥
no-multiplicity r respects undo = subst (λ { (suc (suc _)) → ⊤ ; _ → ⊥ })
  (trans (sym (count (undo (0 ∷ 0 ∷ [])))) (trans (cong how-many (respects repeated)) (count (undo (0 ∷ []))))) tt
  where
  count : {xs ys : List Nat} → xs ∼[ false ] ys → how-many xs ≡ how-many ys
  count = bag-score adding (λ _ → 1) adding-comm
