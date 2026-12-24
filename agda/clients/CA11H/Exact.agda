{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11H: which pairs the two queries have, for every target and bounds. The
-- statements at the end mention two bounds and an equation alone, and neither a search
-- nor an enumeration.
module CA11H.Exact where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Link.Statement using (flip≅)
open import Meaning.Demand using (_yields_; nat; _⊗_)
open import Search.Certificate using (Translation; source; complete)
open import Agda.Builtin.Nat using (_==_)
open import CA10F.Closed using (walk; single)
open import CA10F.Exact using (down; down≅; ≤-prop; ≤-trans)
open import CA11H.Workload
open import CA11H.Linked
open import CA11H.Closed
open import CA11H.Direct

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

loosely : (t b c : Nat) → List (Nat × Nat)
loosely t b c = each (downwards b) λ g → each (downwards c) λ y → when (t == (g + (y + y))) (each (downwards b) λ x → one (x , y))

-- A finished search has the pairs of the nested loops, in their order.
found : (t b c fuel : Nat) → (b + c) ≤ fuel → result tied t b c fuel ≡ outcome (direct t b c) exhausted
found t b c fuel e = trans (closed tied t b c fuel)
  (enough c b fuel _ _ e λ x f p → last-draw c f _ _ p λ y → tested t (x + (y + y)) refl)

loosely-found : (t b c fuel : Nat) → (b + (c + b)) ≤ fuel → result loose t b c fuel ≡ outcome (loosely t b c) exhausted
loosely-found t b c fuel e = trans (closed loose t b c fuel)
  (enough (c + b) b fuel _ _ e λ g f p → enough b c f _ _ p λ y h q → tested t (g + (y + y)) (last-draw b h _ _ q λ x → refl))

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

-- What the query is for.
Pays : (t b c x y : Nat) → Set
Pays t b c x y = (x ≤ b) × (y ≤ c) × ((x + (y + y)) ≡ t)

direct≅ : (t b c x y : Nat) → (x , y) ∈ direct t b c ≅ Pays t b c x y
direct≅ t b c x y =
  ∈-each (downwards b) _ ∘≅ Σ≅ (λ x′ → ×≅ (downwards≅ b x′)
    (∈-each (downwards c) _ ∘≅ Σ≅ λ y′ → ×≅ (downwards≅ c y′) (test≅ t _ _ ∘≅ ×≅ id≅ fields))) ∘≅ iso
  (λ { (_ , p , _ , q , e , refl , refl) → p , q , e }) (λ { (p , q , e) → x , p , y , q , e , refl , refl })
  (λ { (_ , _ , _ , _ , _ , refl , refl) → refl }) (λ _ → refl)

loosely≅ : (t b c x y : Nat) → (x , y) ∈ loosely t b c ≅ (x ≤ b) × (Σ Nat λ g → Pays t b c g y)
loosely≅ t b c x y =
  ∈-each (downwards b) _ ∘≅ Σ≅ (λ g → ×≅ (downwards≅ b g)
    (∈-each (downwards c) _ ∘≅ Σ≅ λ y′ → ×≅ (downwards≅ c y′) (test≅ t _ _ ∘≅ ×≅ id≅
      (∈-each (downwards b) _ ∘≅ Σ≅ λ x′ → ×≅ (downwards≅ b x′) fields)))) ∘≅ iso
  (λ { (g , p , _ , q , e , _ , r , refl , refl) → r , g , p , q , e }) (λ { (r , g , p , q , e) → g , p , y , q , e , x , r , refl , refl })
  (λ { (_ , _ , _ , _ , _ , _ , _ , refl , refl) → refl }) (λ _ → refl)

private
  -- The source derivations of an exhausted run whose list is known.
  meaning : (w : Query) (t b c fuel : Nat) {xs : List (Nat × Nat)} → result w t b c fuel ≡ outcome xs exhausted
          → {v : Nat × Nat} → _yields_ {nat ⊗ nat} (source-of w t b c) v ≅ v ∈ xs
  meaning w t b c fuel e {v} = flip≅ (subst (λ o → (x : Exhausted (status o)) → v ∈ answers o ≅ _yields_ {nat ⊗ nat} (source-of w t b c) v) e
    (λ x → complete (certified w t b c fuel) x) tt)

------------------------------------------------------------------------
-- For every target and bounds

-- The source yields exactly the ways to pay.
change-yields : (t b c x y : Nat) → _yields_ {nat ⊗ nat} (source-of tied t b c) (x , y) ≅ Pays t b c x y
change-yields t b c x y = meaning tied t b c (b + c) (found t b c (b + c) (≤-refl (b + c))) ∘≅ direct≅ t b c x y

-- Each in one way, since bounds and equations of numbers have one proof.
once : (t b c x y : Nat) (d e : _yields_ {nat ⊗ nat} (source-of tied t b c) (x , y)) → d ≡ e
once t b c x y d e = trans (sym (from-to i d)) (trans (cong (from i) (one-proof (to i d) (to i e))) (from-to i e))
  where
  i = change-yields t b c x y
  one-proof : (p q : Pays t b c x y) → p ≡ q
  one-proof (p , q , e) (p′ , q′ , e′) with ≤-prop x b p p′ | ≤-prop y c q q′ | same-number e e′
  ... | refl | refl | refl = refl

-- A returned pair pays, at any fuel; and what a finished search leaves out doesn't.
pays : (t b c fuel x y : Nat) → (x , y) ∈ answers (result tied t b c fuel) → Pays t b c x y
pays t b c fuel x y m = to (change-yields t b c x y) (source (certified tied t b c fuel) m)

all-there : (t b c fuel x y : Nat) → Exhausted (status (result tied t b c fuel)) → Pays t b c x y → (x , y) ∈ answers (result tied t b c fuel)
all-there t b c fuel x y e p = from (complete (certified tied t b c fuel) e) (from (change-yields t b c x y) p)

-- More than all the coins are worth.
too-much : (t b c x y : Nat) → suc (b + (c + c)) ≤ t → Pays t b c x y → ⊥
too-much t b c x y e (p , q , refl) = over (x + (y + y)) (≤-trans (suc (x + (y + y))) (suc (b + (c + c))) (x + (y + y)) (plus x b (y + y) (c + c) p (plus y c y c q q)) e)
  where
  over : (n : Nat) → suc n ≤ n → ⊥
  over (suc n) p = over n p
  plus : (k m l n : Nat) → k ≤ m → l ≤ n → (k + l) ≤ (m + n)
  plus zero    m       l n p q = ≤-trans l n (m + n) q (more m n)
  plus (suc k) (suc m) l n p q = plus k m l n p q

nothing-found : (t b c fuel : Nat) → suc (b + (c + c)) ≤ t → (b + c) ≤ fuel → result tied t b c fuel ≡ outcome [] exhausted
nothing-found t b c fuel e f = trans (found t b c fuel f) (cong (λ xs → outcome xs exhausted) (none (direct t b c) λ { (x , y) m → too-much t b c x y e (to (direct≅ t b c x y) m) }))
  where
  none : {A : Set} (xs : List A) → ((v : A) → v ∈ xs → ⊥) → xs ≡ []
  none []       h = refl
  none (x ∷ xs) h = ⊥-elim (h x (inl refl))

------------------------------------------------------------------------
-- The guard with a draw of its own

-- It says something of the number `g` that was drawn for it, and nothing of `x`.
redrawn-yields : (t b c x y : Nat) → _yields_ {nat ⊗ nat} (source-of loose t b c) (x , y) ≅ (x ≤ b) × (Σ Nat λ g → Pays t b c g y)
redrawn-yields t b c x y = meaning loose t b c (b + (c + b)) (loosely-found t b c (b + (c + b)) (≤-refl (b + (c + b)))) ∘≅ loosely≅ t b c x y

-- One unit paid with no coin at all.
invalid : (b c : Nat) → _yields_ {nat ⊗ nat} (source-of loose 1 (suc b) c) (0 , 0)
invalid b c = from (redrawn-yields 1 (suc b) c 0 0) (tt , 1 , tt , tt , refl)

never-invalid : (b c : Nat) → _yields_ {nat ⊗ nat} (source-of tied 1 b c) (0 , 0) → ⊥
never-invalid b c d = absurd (to (change-yields 1 b c 0 0) d)
  where
  absurd : Pays 1 b c 0 0 → ⊥
  absurd (_ , _ , ())

-- So the program with the second draw translates `change` there under no proof at all.
no-translation : (b c : Nat) → Translation {nat ⊗ nat} (source-of tied 1 (suc b) c) (tree loose 1 (suc b) c) → ⊥
no-translation b c t = never-invalid (suc b) c (from (t (0 , 0)) (to (translation-of loose 1 (suc b) c (0 , 0)) (invalid b c)))
