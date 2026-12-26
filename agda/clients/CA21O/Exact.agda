{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21O: which pairs the query with the fee has, for every target and bounds. The
-- statements at the end mention two bounds and an equation, and neither a search nor an
-- enumeration. The lemmas that are private in CA11H.Exact are proved again here.
module CA21O.Exact where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Link.Statement using (flip≅)
open import Meaning.Demand using (_yields_; nat; _⊗_)
open import Search.Certificate using (source; complete)
open import Agda.Builtin.Nat using (_==_)
open import CA10F.Closed using (walk; single)
open import CA10F.Exact using (down; down≅; ≤-prop; ≤-trans)
open import CA11H.Closed using (only-if)
open import CA11H.Direct using (downwards; when)
open import CA21O.Source
open import CA21O.Closed

------------------------------------------------------------------------
-- With enough fuel, a walk is an enumeration

private
  downwards≡ : (m : Nat) → downwards m ≡ down m
  downwards≡ zero    = refl
  downwards≡ (suc m) = cong (suc m ∷_) (downwards≡ m)

  _⧺[] : {A : Set} (xs : List A) → (xs ++ []) ≡ xs
  [] ⧺[]       = refl
  (x ∷ xs) ⧺[] = cong (x ∷_) (xs ⧺[])

  joined : {A : Set} {o o′ : Outcome A} {xs ys : List A} → o ≡ outcome xs exhausted → o′ ≡ outcome ys exhausted
         → join o o′ ≡ outcome (xs ++ ys) exhausted
  joined refl refl = refl

  more : (m c : Nat) → c ≤ (m + c)
  more zero    c = ≤-refl c
  more (suc m) c = ≤-suc c (m + c) (more m c)

  +0 : (m : Nat) → (m + zero) ≤ m
  +0 zero    = tt
  +0 (suc m) = +0 m

  -- The rest needs `c` of its own, after any number drawn.
  enough : {A : Set} (c m f : Nat) (K : Nat → Nat → Outcome A) (L : Nat → List A) → (m + c) ≤ f
         → ((x g : Nat) → c ≤ g → K x g ≡ outcome (L x) exhausted) → walk f m K ≡ outcome (each (downwards m) L) exhausted
  enough c zero    f       K L e h = trans (h zero f e) (cong (λ xs → outcome xs exhausted) (sym (L zero ⧺[])))
  enough c (suc m) (suc f) K L e h = joined (h (suc m) f (≤-trans c (m + c) f (more m c) e)) (enough c m f K L e h)

  last-draw : {A : Set} (m f : Nat) (K : Nat → Outcome A) (L : Nat → List A) → m ≤ f
            → ((x : Nat) → K x ≡ outcome (L x) exhausted) → walk f m (λ x _ → K x) ≡ outcome (each (downwards m) L) exhausted
  last-draw m f K L e h = enough zero m f _ L (≤-trans (m + zero) m f (+0 m) e) λ x _ _ → h x

  tested : {A : Set} (t k : Nat) {o : Outcome A} {xs : List A} → o ≡ outcome xs exhausted → only-if t k o ≡ outcome (when (t == k) xs) exhausted
  tested zero    zero    e = e
  tested zero    (suc k) e = refl
  tested (suc t) zero    e = refl
  tested (suc t) (suc k) e = tested t k e

-- The nested loops, in the order of the search: the most twos first, and for each number of
-- them the most ones first.
paying : (t b c : Nat) → List (Nat × Nat)
paying t b c = each (downwards c) λ y → each (downwards b) λ x → when (t == worth x y) (one (x , y))

private
  +-swap : (b c : Nat) → c + b ≡ b + c
  +-swap b zero    = sym (zeros b)
    where
    zeros : (n : Nat) → n + zero ≡ n
    zeros zero    = refl
    zeros (suc n) = cong suc (zeros n)
  +-swap b (suc c) = trans (cong suc (+-swap b c)) (sym (sucs b c))
    where
    sucs : (m n : Nat) → m + suc n ≡ suc (m + n)
    sucs zero    n = refl
    sucs (suc m) n = cong suc (sucs m n)

-- A finished search has exactly these pairs, in this order.
found : (t b c fuel : Nat) → (b + c) ≤ fuel → result t b c fuel ≡ outcome (paying t b c) exhausted
found t b c fuel e = trans (closed t b c fuel)
  (enough b c fuel _ _ (subst (_≤ fuel) (sym (+-swap b c)) e) λ y f p → last-draw b f _ _ p λ x → tested t (worth x y) refl)

------------------------------------------------------------------------
-- The same pairs, by inequalities and an equation

private
  both≡ : {a b c d : Nat} → a ≡ c → b ≡ d → (a , b) ≡ (c , d)
  both≡ refl refl = refl

  -- An equation of pairs is two equations.
  fields : {a b c d : Nat} → ((a , b) ∈ one (c , d)) ≅ (c ≡ a) × (d ≡ b)
  fields = ∈-one ∘≅ iso (λ e → cong fst e , cong snd e) (λ { (e , f) → both≡ e f }) back forth
    where
    back : {x y : Nat × Nat} (e : x ≡ y) → both≡ (cong fst e) (cong snd e) ≡ e
    back refl = refl
    forth : {a b c d : Nat} (p : (a ≡ c) × (b ≡ d)) → (cong fst (both≡ (fst p) (snd p)) , cong snd (both≡ (fst p) (snd p))) ≡ p
    forth (refl , refl) = refl

  same-number : {m n : Nat} (p q : m ≡ n) → p ≡ q
  same-number = unique _≟_

  -- The Boolean test that the loops compile to is the equation.
  test≅ : {A : Set} {v : A} (t k : Nat) (xs : List A) → (v ∈ when (t == k) xs) ≅ (k ≡ t) × (v ∈ xs)
  test≅ zero    zero    xs = iso (refl ,_) snd (λ _ → refl) (λ { (e , m) → cong (_, m) (same-number refl e) })
  test≅ zero    (suc k) xs = iso (λ ()) (λ { (() , _) }) (λ ()) (λ { (() , _) })
  test≅ (suc t) zero    xs = iso (λ ()) (λ { (() , _) }) (λ ()) (λ { (() , _) })
  test≅ (suc t) (suc k) xs = test≅ t k xs ∘≅ ×≅ (iso (cong suc) (cong before) (λ _ → same-number _ _) (λ _ → same-number _ _)) id≅
    where
    before : Nat → Nat
    before zero    = zero
    before (suc n) = n

  downwards≅ : (m x : Nat) → x ∈ downwards m ≅ x ≤ m
  downwards≅ m x = subst (λ xs → x ∈ xs ≅ x ≤ m) (sym (downwards≡ m)) (down≅ m x)

-- What the query is for: x ones and y twos, within their bounds, that pay t with the fee.
Pays : (t b c x y : Nat) → Set
Pays t b c x y = (x ≤ b) × (y ≤ c) × (((y + suc y) + x) ≡ t)

paying≅ : (t b c x y : Nat) → (x , y) ∈ paying t b c ≅ Pays t b c x y
paying≅ t b c x y =
  ∈-each (downwards c) _ ∘≅ Σ≅ (λ y′ → ×≅ (downwards≅ c y′)
    (∈-each (downwards b) _ ∘≅ Σ≅ λ x′ → ×≅ (downwards≅ b x′) (test≅ t _ _ ∘≅ ×≅ id≅ fields))) ∘≅ iso
  (λ { (_ , q , _ , p , e , refl , refl) → p , q , e }) (λ { (p , q , e) → y , q , x , p , e , refl , refl })
  (λ { (_ , _ , _ , _ , _ , refl , refl) → refl }) (λ _ → refl)

------------------------------------------------------------------------
-- For every target and bounds

-- The source yields exactly the ways to pay. The derivations of a pair correspond one to one
-- to the proofs that it pays, in both directions.
fee-yields : (t b c x y : Nat) → _yields_ {nat ⊗ nat} (source-of t b c) (x , y) ≅ Pays t b c x y
fee-yields t b c x y = flip≅ (subst (λ o → (e : Exhausted (status o)) → (x , y) ∈ answers o ≅ _yields_ {nat ⊗ nat} (source-of t b c) (x , y))
  (found t b c (b + c) (≤-refl (b + c))) (λ e → complete (certified t b c (b + c)) e) tt) ∘≅ paying≅ t b c x y

-- There is one proof, since bounds and equations of numbers have one. So each payment has
-- one derivation, though y is used three times.
once : (t b c x y : Nat) (d e : _yields_ {nat ⊗ nat} (source-of t b c) (x , y)) → d ≡ e
once t b c x y d e = trans (sym (from-to i d)) (trans (cong (from i) (one-proof (to i d) (to i e))) (from-to i e))
  where
  i = fee-yields t b c x y
  one-proof : (p q : Pays t b c x y) → p ≡ q
  one-proof (p , q , e) (p′ , q′ , e′) with ≤-prop x b p p′ | ≤-prop y c q q′ | same-number e e′
  ... | refl | refl | refl = refl

-- And it stands once in the list of a finished search.
listed-once : (t b c x y : Nat) (i j : (x , y) ∈ paying t b c) → i ≡ j
listed-once t b c x y i j = trans (sym (from-to k i)) (trans (cong (from k) (once t b c x y (to k i) (to k j))) (from-to k j))
  where
  k = paying≅ t b c x y ∘≅ flip≅ (fee-yields t b c x y)

-- A returned pair pays, at any fuel. What a finished search leaves out doesn't.
pays : (t b c fuel x y : Nat) → (x , y) ∈ answers (result t b c fuel) → Pays t b c x y
pays t b c fuel x y m = to (fee-yields t b c x y) (source (certified t b c fuel) m)

all-there : (t b c fuel x y : Nat) → Exhausted (status (result t b c fuel)) → Pays t b c x y → (x , y) ∈ answers (result t b c fuel)
all-there t b c fuel x y e p = from (complete (certified t b c fuel) e) (from (fee-yields t b c x y) p)

------------------------------------------------------------------------
-- The two ends

-- Without the fee nothing is paid, whatever the bounds are.
below-the-fee : (b c x y : Nat) → _yields_ {nat ⊗ nat} (source-of 0 b c) (x , y) → ⊥
below-the-fee b c x y d = positive x y (snd (snd (to (fee-yields 0 b c x y) d)))
  where
  positive : (x y : Nat) → ((y + suc y) + x) ≡ 0 → ⊥
  positive x zero    ()
  positive x (suc y) ()

-- The most that can be paid is every coin and the fee, and there is that payment.
highest : (b c : Nat) → _yields_ {nat ⊗ nat} (source-of ((c + suc c) + b) b c) (b , c)
highest b c = from (fee-yields _ b c b c) (≤-refl b , ≤-refl c , refl)

private
  over : (n : Nat) → suc n ≤ n → ⊥
  over (suc n) p = over n p
  plus : (k m l n : Nat) → k ≤ m → l ≤ n → (k + l) ≤ (m + n)
  plus zero    m       l n p q = ≤-trans l n (m + n) q (more m n)
  plus (suc k) (suc m) l n p q = plus k m l n p q

too-high : (t b c x y : Nat) → suc ((c + suc c) + b) ≤ t → _yields_ {nat ⊗ nat} (source-of t b c) (x , y) → ⊥
too-high t b c x y e d = by (to (fee-yields t b c x y) d)
  where
  by : Pays t b c x y → ⊥
  by (p , q , refl) = over ((y + suc y) + x) (≤-trans (suc ((y + suc y) + x)) (suc ((c + suc c) + b)) ((y + suc y) + x)
    (plus (y + suc y) (c + suc c) x b (plus y c (suc y) (suc c) q q) p) e)
