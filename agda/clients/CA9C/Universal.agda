{-# OPTIONS --safe --cubical-compatible #-}

-- Universal properties (step CA9C, section 1). The objects are types of successful
-- occurrences, the maps are functions, and two maps are equal when they agree at
-- every argument. `Occ (both-of t u)` holds the occurrences of an actual program that
-- computes a pair. It isn't defined from the properties proved of it here.
module CA9C.Universal where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Supplies using (_occurs-in_; siblings) renaming (Within to Allocated)
open import Link.Follow
open import Meaning.Approximation using (Prop; pair≡)
open import CA9C.Partial
open import CA9C.Pairs

-- A successful occurrence: a value and the way that it was reached. Two occurrences
-- of one value may differ, as in `0 ⁇ 0`.
Occ : {A : Set} → Tree A → Set
Occ {A} t = Σ A (Derivation [] t)

-- The alternatives that it read, and no others.
report : {A : Set} (t : Tree A) → Occ t → Decisions
report t (_ , d) = final [] t d

-- What an occurrence reports was read: it is a choice of the tree.
was-read : {A : Set} {v : A} (δ : Decisions) (t : Tree A) (d : Derivation δ t v) (i : ID) (b : Bool)
         → decided i (final δ t d) ≡ just b → (decided i δ ≡ just b) ⊎ (i occurs-in t)
was-readC : {A : Set} {v : A} (m : Maybe Bool) (δ : Decisions) (j : ID) (l r : Tree A) (d : DerivationC m δ j l r v) (i : ID) (b : Bool)
          → decided i (finalC m δ j l r d) ≡ just b → (decided i δ ≡ just b) ⊎ (i occurs-in choice j l r)
was-read δ (ret _)        d i b e = inl e
was-read δ (choice j l r) d i b e = was-readC (decided j δ) δ j l r d i b e
was-readC (just false) δ j l r d i b e with was-read δ l d i b e
... | inl x = inl x
... | inr o = inr (inr (inl o))
was-readC (just true)  δ j l r d i b e with was-read δ r d i b e
... | inl x = inl x
... | inr o = inr (inr (inr o))
was-readC nothing δ j l r (inl d) i b e with same-id i j | was-read _ l d i b e
... | yes s | _     = inr (inl s)
... | no n  | inl x = inl (trans (sym (decided-other i j false δ n)) x)
... | no n  | inr o = inr (inr (inl o))
was-readC nothing δ j l r (inr d) i b e with same-id i j | was-read _ r d i b e
... | yes s | _     = inr (inl s)
... | no n  | inl x = inl (trans (sym (decided-other i j true δ n)) x)
... | no n  | inr o = inr (inr (inr o))

module _ {A B : Set} (uᴬ : {x y : A} → Prop (x ≡ y)) (uᴮ : {x y : B} → Prop (x ≡ y)) (t : Tree A) (u : Tree B) where

  Fit : Occ t → Occ u → Set
  Fit x y = Compatible (report t x) (report u y)

  private
    P : Set
    P = Occ (both-of t u)
    at : (v : A) (w : B) → Derivation [] (both-of t u) (v , w) ≅ Pairs [] t v u w
    at v w = pairs≅ uᴬ uᴮ (pair-prop uᴬ uᴮ) (joint-both t u v w) []

  -- As one correspondence, over all values.
  occurrences : P ≅ Σ (Occ t) λ x → Σ (Occ u) λ y → Fit x y
  occurrences = Σ≅ (λ { (v , w) → at v w }) ∘≅ iso
    (λ { ((v , w) , d , e , c) → (v , d) , (w , e) , c }) (λ { ((v , d) , (w , e) , c) → (v , w) , d , e , c })
    (λ _ → refl) (λ _ → refl)

  π₁ : P → Occ t
  π₁ p = fst (to occurrences p)
  π₂ : P → Occ u
  π₂ p = fst (snd (to occurrences p))

  -- The projections keep the values and lose no branch that was read.
  π-value : (p : P) → (fst (π₁ p) , fst (π₂ p)) ≡ fst p
  π-value p = refl
  π-report : (p : P) → report (both-of t u) p ≈ merge (report t (π₁ p)) (report u (π₂ p))
  π-report ((v , w) , d) = pairs-end uᴬ uᴮ (pair-prop uᴬ uᴮ) (joint-both t u v w) [] d

  π-fit : (p : P) → Fit (π₁ p) (π₂ p)
  π-fit p = snd (snd (to occurrences p))

  -- Two maps from one context that fit at every point factor through `P`, in one way.
  module _ {X : Set} (f : X → Occ t) (g : X → Occ u) (fit : (x : X) → Fit (f x) (g x)) where
    pairing : X → P
    pairing x = from occurrences (f x , g x , fit x)

    pairing-π₁ : (x : X) → π₁ (pairing x) ≡ f x
    pairing-π₁ x = cong fst (to-from occurrences (f x , g x , fit x))
    pairing-π₂ : (x : X) → π₂ (pairing x) ≡ g x
    pairing-π₂ x = cong (λ y → fst (snd y)) (to-from occurrences (f x , g x , fit x))

    pairing-unique : (h : X → P) → ((x : X) → π₁ (h x) ≡ f x) → ((x : X) → π₂ (h x) ≡ g x) → (x : X) → h x ≡ pairing x
    pairing-unique h a b x = trans (sym (from-to occurrences (h x))) (cong (from occurrences) (same (a x) (b x)))
      where
      same : {y z : Σ (Occ t) λ x → Σ (Occ u) λ y → Fit x y} → fst y ≡ fst z → fst (snd y) ≡ fst (snd z) → y ≡ z
      same {y , z , c} {.y , .z , c′} refl refl = cong (λ c → y , z , c) (compatible-prop (report t y) (report u z) c c′)

  ----------------------------------------------------------------------
  -- Independent: no identity occurs on both sides. Then everything fits, and `P` is
  -- the product. That every choice is read isn't needed.

  Independent : Set
  Independent = (i : ID) → i occurs-in t → i occurs-in u → ⊥

  independent-fit : Independent → (x : Occ t) (y : Occ u) → Fit x y
  independent-fit apart (v , d) (w , e) = is-compatible (final [] t d) (final [] u e) λ i b c h k →
    clash i (was-read [] t d i b h) (was-read [] u e i c k)
    where
    clash : (i : ID) {b c : Bool} → (decided i [] ≡ just b) ⊎ (i occurs-in t) → (decided i [] ≡ just c) ⊎ (i occurs-in u) → b ≡ c
    clash i (inl n) _       = ⊥-elim (nothing≢just n)
    clash i (inr _) (inl n) = ⊥-elim (nothing≢just n)
    clash i (inr o) (inr q) = ⊥-elim (apart i o q)

  product≅ : Independent → P ≅ Occ t × Occ u
  product≅ apart = occurrences ∘≅ Σ≅ λ x → iso fst (λ y → y , independent-fit apart x y)
    (λ { (y , c) → cong (y ,_) (compatible-prop (report t x) (report u y) _ c) }) (λ _ → refl)

  -- Here independent allocation comes in: two sibling supplies share no identity.
  allocated-apart : (s : Supply) → Allocated (left s) t → Allocated (right s) u → Independent
  allocated-apart s a b i o q = siblings s (a o) (b q)

  ----------------------------------------------------------------------
  -- Total reports on one fixed domain. Then to fit is to report the same table, and
  -- `P` is the pullback of the two reports.

  module Total (D : List ID) (full : (x : Occ t) → Fills D (report t x)) (full′ : (y : Occ u) → Fills D (report u y)) where
    label : Occ t → List (Maybe Bool)
    label x = table D (report t x)
    label′ : Occ u → List (Maybe Bool)
    label′ y = table D (report u y)

    to-equal : (x : Occ t) (y : Occ u) → Fit x y → label x ≡ label′ y
    to-equal x y c = full-equal D _ _ (full x) (full′ y) (agrees (report t x) (report u y) c)
    to-fit : (x : Occ t) (y : Occ u) → label x ≡ label′ y → Fit x y
    to-fit x y e = is-compatible (report t x) (report u y) (equal-full D _ _ (full x) e)

    square : (p : P) → label (π₁ p) ≡ label′ (π₂ p)
    square p = to-equal (π₁ p) (π₂ p) (π-fit p)

    -- Equality of tables has one witness (Hedberg), so agreement isn't counted.
    pullback≅ : P ≅ Σ (Occ t) λ x → Σ (Occ u) λ y → label x ≡ label′ y
    pullback≅ = occurrences ∘≅ Σ≅ λ x → Σ≅ λ y → iso (to-equal x y) (to-fit x y)
      (λ c → compatible-prop (report t x) (report u y) _ c) (λ e → unique tables _ e)

    module _ {X : Set} (f : X → Occ t) (g : X → Occ u) (commutes : (x : X) → label (f x) ≡ label′ (g x)) where
      private
        fit : (x : X) → Fit (f x) (g x)
        fit x = to-fit (f x) (g x) (commutes x)
      factor : X → P
      factor = pairing f g fit
      factor-π₁ : (x : X) → π₁ (factor x) ≡ f x
      factor-π₁ = pairing-π₁ f g fit
      factor-π₂ : (x : X) → π₂ (factor x) ≡ g x
      factor-π₂ = pairing-π₂ f g fit
      factor-unique : (h : X → P) → ((x : X) → π₁ (h x) ≡ f x) → ((x : X) → π₂ (h x) ≡ g x) → (x : X) → h x ≡ factor x
      factor-unique = pairing-unique f g fit

------------------------------------------------------------------------
-- One computation used twice. Two occurrences of ONE tree that fit are the same
-- occurrence, also when they leave choices open. So the pairs are the diagonal, and
-- total reports aren't needed for that.

module _ {A : Set} (uᴬ : {x y : A} → Prop (x ≡ y)) (t : Tree A) where

  fit-same : (x y : Occ t) → Fit uᴬ uᴬ t t x y → x ≡ y
  fit-same (v , d) (w , e) c = go (just-injective (trans (sym (followed [] ω t d (left-in l))) (followed [] ω t e (right-in l)))) d e (left-in l) (right-in l)
    where
    ω = merge (final [] t d) (final [] t e)
    l : Least (final [] t d) (final [] t e) ω
    l = merge-least _ _ (agrees (final [] t d) (final [] t e) c)
    go : {v w : A} → v ≡ w → (d : Derivation [] t v) (e : Derivation [] t w) → Into (final [] t d) ω → Into (final [] t e) ω
       → _≡_ {A = Occ t} (v , d) (w , e)
    go refl d e f g = cong (_ ,_) (led-once uᴬ [] ω t d e f g)

  fits-itself : (x : Occ t) → Fit uᴬ uᴬ t t x x
  fits-itself x = is-compatible (report t x) (report t x) λ i b c e f → just-injective (trans (sym e) f)

  diagonal≅ : Occ (both-of t t) ≅ Occ t
  diagonal≅ = occurrences uᴬ uᴬ t t ∘≅ iso fst (λ x → x , x , fits-itself x) (λ { (x , y , c) → on (fit-same x y c) c }) (λ _ → refl)
    where
    on : {x y : Occ t} (e : x ≡ y) (c : Fit uᴬ uᴬ t t x y) → _≡_ {A = Σ (Occ t) λ x → Σ (Occ t) λ y → Fit uᴬ uᴬ t t x y} (x , x , fits-itself x) (x , y , c)
    on {x} refl c = cong (λ c → x , x , c) (compatible-prop (report t x) (report t x) _ c)
