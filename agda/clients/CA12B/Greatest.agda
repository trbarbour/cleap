{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12B: the greatest number of open choices, over all paths or over those with
-- one kind of end, by recursion on the tree. No list of paths or answers is made.
-- For all paths it is `need` of CA10E.
module CA12B.Greatest where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import CA10E.Budgets using (≤-trans)
open import CA10E.Fuel using (need; needC)
open import CA11E.Price using (≤-antisym)
open import CA12B.Paths

private variable
  A P Q : Set

------------------------------------------------------------------------
-- The greatest value of `f` where `W` holds; `nothing` when it holds nowhere

IsGreatest : (P → Set) → (P → Nat) → Maybe Nat → Set
IsGreatest {P} W f nothing  = (p : P) → W p → ⊥
IsGreatest {P} W f (just m) = ((p : P) → W p → f p ≤ m) × Σ P λ p → W p × (f p ≡ m)

greatest-unique : {W : P → Set} {f : P → Nat} (m n : Maybe Nat) → IsGreatest W f m → IsGreatest W f n → m ≡ n
greatest-unique nothing  nothing  g h = refl
greatest-unique nothing  (just n) g (_ , p , w , _) = ⊥-elim (g p w)
greatest-unique (just m) nothing  (_ , p , w , _) h = ⊥-elim (h p w)
greatest-unique (just m) (just n) (b , p , w , e) (c , q , x , k) =
  cong just (≤-antisym m n (subst (_≤ n) e (c p w)) (subst (_≤ m) k (b q x)))

≤-maxˡ : (m n : Nat) → m ≤ max m n
≤-maxˡ m n = fst (max-≤ m n (max m n) (≤-refl (max m n)))

≤-maxʳ : (m n : Nat) → n ≤ max m n
≤-maxʳ m n = snd (max-≤ m n (max m n) (≤-refl (max m n)))

max-is : (m n : Nat) → (max m n ≡ m) ⊎ (max m n ≡ n)
max-is zero    n       = inr refl
max-is (suc m) zero    = inl refl
max-is (suc m) (suc n) with max-is m n
... | inl e = inl (cong suc e)
... | inr e = inr (cong suc e)

-- One open choice above two sides.
above : Maybe Nat → Maybe Nat → Maybe Nat
above nothing  nothing  = nothing
above nothing  (just n) = just (suc n)
above (just m) nothing  = just (suc m)
above (just m) (just n) = just (suc (max m n))

above-greatest : {V : P → Set} {W : Q → Set} {f : P → Nat} {g : Q → Nat} {X : P ⊎ Q → Set} {h : P ⊎ Q → Nat}
               → ((p : P) → X (inl p) → V p) → ((p : P) → V p → X (inl p))
               → ((q : Q) → X (inr q) → W q) → ((q : Q) → W q → X (inr q))
               → ((p : P) → h (inl p) ≡ suc (f p)) → ((q : Q) → h (inr q) ≡ suc (g q))
               → (m n : Maybe Nat) → IsGreatest V f m → IsGreatest W g n → IsGreatest X h (above m n)
above-greatest v⁻ v⁺ w⁻ w⁺ hˡ hʳ nothing nothing a b = λ { (inl p) x → a p (v⁻ p x) ; (inr q) x → b q (w⁻ q x) }
above-greatest v⁻ v⁺ w⁻ w⁺ hˡ hʳ nothing (just n) a (b , q , w , e) =
  (λ { (inl p) x → ⊥-elim (a p (v⁻ p x)) ; (inr q) x → subst (_≤ suc n) (sym (hʳ q)) (b q (w⁻ q x)) })
  , inr q , w⁺ q w , trans (hʳ q) (cong suc e)
above-greatest v⁻ v⁺ w⁻ w⁺ hˡ hʳ (just m) nothing (a , p , v , e) b =
  (λ { (inl p) x → subst (_≤ suc m) (sym (hˡ p)) (a p (v⁻ p x)) ; (inr q) x → ⊥-elim (b q (w⁻ q x)) })
  , inl p , v⁺ p v , trans (hˡ p) (cong suc e)
above-greatest {f = f} {g = g} {X = X} {h = h} v⁻ v⁺ w⁻ w⁺ hˡ hʳ (just m) (just n) (a , p , v , e) (b , q , w , k) =
  (λ { (inl p) x → subst (_≤ suc (max m n)) (sym (hˡ p)) (≤-trans (f p) m (max m n) (a p (v⁻ p x)) (≤-maxˡ m n))
     ; (inr q) x → subst (_≤ suc (max m n)) (sym (hʳ q)) (≤-trans (g q) n (max m n) (b q (w⁻ q x)) (≤-maxʳ m n)) })
  , attained (max-is m n)
  where
  attained : (max m n ≡ m) ⊎ (max m n ≡ n) → Σ _ λ s → X s × (h s ≡ suc (max m n))
  attained (inl l) = inl p , v⁺ p v , trans (hˡ p) (cong suc (trans e (sym l)))
  attained (inr r) = inr q , w⁺ q w , trans (hʳ q) (cong suc (trans k (sym r)))

------------------------------------------------------------------------
-- Over the paths whose end is wanted

True : Bool → Set
True true  = ⊤
True false = ⊥

Wanted : (End A → Bool) → (δ : Decisions) (t : Tree A) → Terminal δ t → Set
Wanted want δ t p = True (want (end δ t p))

here : Bool → Maybe Nat
here true  = just zero
here false = nothing

most  : (End A → Bool) → Decisions → Tree A → Maybe Nat
mostC : (End A → Bool) → Maybe Bool → Decisions → ID → Tree A → Tree A → Maybe Nat
most want δ (ret w)        = here (want (returned w))
most want δ (choice i l r) = mostC want (decided i δ) δ i l r
most want δ fail           = here (want failed)
mostC want (just false) δ i l r = most want δ l
mostC want (just true)  δ i l r = most want δ r
mostC want nothing      δ i l r = above (most want ((i , false) ∷ δ) l) (most want ((i , true) ∷ δ) r)

private
  here-greatest : (b : Bool) → IsGreatest {P = ⊤} (λ _ → True b) (λ _ → zero) (here b)
  here-greatest true  = (λ _ _ → tt) , tt , tt , refl
  here-greatest false = λ _ w → w

most-greatest  : (want : End A → Bool) (δ : Decisions) (t : Tree A) → IsGreatest (Wanted want δ t) (fresh δ t) (most want δ t)
most-greatestC : (want : End A → Bool) (d : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A)
               → IsGreatest (λ p → True (want (endC d δ i l r p))) (freshC d δ i l r) (mostC want d δ i l r)
most-greatest want δ (ret w)        = here-greatest (want (returned w))
most-greatest want δ (choice i l r) = most-greatestC want (decided i δ) δ i l r
most-greatest want δ fail           = here-greatest (want failed)
most-greatestC want (just false) δ i l r = most-greatest want δ l
most-greatestC want (just true)  δ i l r = most-greatest want δ r
most-greatestC want nothing      δ i l r =
  above-greatest (λ _ x → x) (λ _ x → x) (λ _ x → x) (λ _ x → x) (λ _ → refl) (λ _ → refl) _ _ (most-greatest want _ l) (most-greatest want _ r)

------------------------------------------------------------------------
-- `need` is the greatest over ALL paths, and some path has it

any : End A → Bool
any _ = true

most-need  : (δ : Decisions) (t : Tree A) → most any δ t ≡ just (need δ t)
most-needC : (d : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) → mostC any d δ i l r ≡ just (needC d δ i l r)
most-need δ (ret _)        = refl
most-need δ (choice i l r) = most-needC (decided i δ) δ i l r
most-need δ fail           = refl
most-needC (just false) δ i l r = most-need δ l
most-needC (just true)  δ i l r = most-need δ r
most-needC nothing      δ i l r = above-both (most-need _ l) (most-need _ r)
  where
  above-both : {x y : Maybe Nat} {m n : Nat} → x ≡ just m → y ≡ just n → above x y ≡ just (suc (max m n))
  above-both refl refl = refl

need-greatest : (δ : Decisions) (t : Tree A) → IsGreatest (λ _ → ⊤) (fresh δ t) (just (need δ t))
need-greatest δ t = subst (IsGreatest (λ _ → ⊤) (fresh δ t)) (most-need δ t) (most-greatest any δ t)

fresh≤need : (δ : Decisions) (t : Tree A) (p : Terminal δ t) → fresh δ t p ≤ need δ t
fresh≤need δ t p = fst (need-greatest δ t) p tt

-- Of two deepest sides it is one of the right one. A tree always has a path.
deepest : (δ : Decisions) (t : Tree A) → Terminal δ t
deepest δ t = fst (snd (need-greatest δ t))

deepest-need : (δ : Decisions) (t : Tree A) → fresh δ t (deepest δ t) ≡ need δ t
deepest-need δ t = snd (snd (snd (need-greatest δ t)))

-- No other number is a bound that a path attains.
need-determined : (δ : Decisions) (t : Tree A) (n : Nat) → IsGreatest (λ _ → ⊤) (fresh δ t) (just n) → n ≡ need δ t
need-determined δ t n g = just-inj (greatest-unique (just n) (just (need δ t)) g (need-greatest δ t))
  where
  just-inj : {m n : Nat} → just m ≡ just n → m ≡ n
  just-inj e = cong (λ { (just m) → m ; nothing → zero }) e
