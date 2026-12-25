{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18D, the paths. For any keys and any earlier decisions, the successful paths of a
-- program correspond one to one to the consistent rows that satisfy the conjunction.
module CA18D.Paths where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Paths
open import CA18D.Word

private variable
  A : Set

pair : {P Q : Set} {p p′ : P} {q q′ : Q} → p ≡ p′ → q ≡ q′ → (p , q) ≡ (p′ , q′)
pair refl refl = refl

------------------------------------------------------------------------
-- There is at most one proof that a row is consistent, or that it fits a search's way.

Preset-unique : (m : Maybe Bool) (b : Bool) (p q : Preset m b) → p ≡ q
Preset-unique nothing  b p q = refl
Preset-unique (just c) b p q = unique _≟ᵇ_ p q

Presets-unique : (n : Nat) (δ : Decisions) (ks : Keys n) (ρ : Bits n) (p q : Presets n δ ks ρ) → p ≡ q
Presets-unique zero    δ _        _       p       q       = refl
Presets-unique (suc n) δ (i , is) (b , ρ) (p , r) (q , s) = pair (Preset-unique (decided i δ) b p q) (Presets-unique n δ is ρ r s)

Alias-unique : (n : Nat) (i : ID) (b : Bool) (ks : Keys n) (ρ : Bits n) (p q : Alias n i b ks ρ) → p ≡ q
Alias-unique zero    i b _        _       p       q       = refl
Alias-unique (suc n) i b (j , js) (c , ρ) (p , r) (q , s) = pair (lone (sameID j i) p q) (Alias-unique n i b js ρ r s)
  where
  lone : (t : Bool) (p q : Same t b c) → p ≡ q
  lone true  p q = unique _≟ᵇ_ p q
  lone false p q = refl

Aliases-unique : (n : Nat) (ks : Keys n) (ρ : Bits n) (p q : Aliases n ks ρ) → p ≡ q
Aliases-unique zero    _        _       p       q       = refl
Aliases-unique (suc n) (i , is) (b , ρ) (p , r) (q , s) = pair (Alias-unique n i b is ρ p q) (Aliases-unique n is ρ r s)

Consistent-unique : (n : Nat) (δ : Decisions) (ks : Keys n) (ρ : Bits n) (p q : Consistent n δ ks ρ) → p ≡ q
Consistent-unique n δ ks ρ (p , r) (q , s) = pair (Presets-unique n δ ks ρ p q) (Aliases-unique n ks ρ r s)

Fits-unique  : (n : Nat) (δ : Decisions) (ks : Keys n) (ρ : Bits n) (p q : Fits n δ ks ρ) → p ≡ q
FitsC-unique : (m : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (is : Keys n) (b : Bool) (ρ : Bits n) (p q : FitsC m n δ i is b ρ) → p ≡ q
Fits-unique zero    δ _        _       p       q       = refl
Fits-unique (suc n) δ (i , is) (b , ρ) p       q       = FitsC-unique (decided i δ) n δ i is b ρ p q
FitsC-unique (just c) n δ i is b ρ (p , r) (q , s) = pair (unique _≟ᵇ_ p q) (Fits-unique n δ is ρ r s)
FitsC-unique nothing  n δ i is b ρ p       q       = Fits-unique n _ is ρ p q

------------------------------------------------------------------------
-- A decision on `i` that is added on the way, against the two demands from the outside

private
  decided-same : (i j : ID) (δ : Decisions) → sameID j i ≡ true → decided j δ ≡ decided i δ
  decided-same i j δ e = cong (λ k → decided k δ) (sameID-sound j i e)

-- `i` was open: later positions with this key now have a decided bit.
added-out : (n : Nat) (i : ID) (b : Bool) (δ : Decisions) (js : Keys n) (ρ : Bits n) → decided i δ ≡ nothing
          → Presets n ((i , b) ∷ δ) js ρ → Alias n i b js ρ × Presets n δ js ρ
added-out zero    i b δ _        _       u p       = tt , tt
added-out (suc n) i b δ (j , js) (c , ρ) u (p , r) with sameID j i | decided-same i j δ
... | true  | e = (p , fst rest) , subst (λ m → Preset m c) (sym (trans (e refl) u)) tt , snd rest
  where rest = added-out n i b δ js ρ u r
... | false | e = (tt , fst rest) , p , snd rest
  where rest = added-out n i b δ js ρ u r

added-in : (n : Nat) (i : ID) (b : Bool) (δ : Decisions) (js : Keys n) (ρ : Bits n)
         → Alias n i b js ρ → Presets n δ js ρ → Presets n ((i , b) ∷ δ) js ρ
added-in zero    i b δ _        _       a       p       = tt
added-in (suc n) i b δ (j , js) (c , ρ) (a , h) (p , r) with sameID j i
... | true  = a , added-in n i b δ js ρ h r
... | false = p , added-in n i b δ js ρ h r

-- `i` was decided: its later positions have the decided bit already.
decided-alias : (n : Nat) (i : ID) (b : Bool) (δ : Decisions) (js : Keys n) (ρ : Bits n) → decided i δ ≡ just b
              → Presets n δ js ρ → Alias n i b js ρ
decided-alias zero    i b δ _        _       u p       = tt
decided-alias (suc n) i b δ (j , js) (c , ρ) u (p , r) = here (sameID j i) refl , decided-alias n i b δ js ρ u r
  where
  here : (t : Bool) → sameID j i ≡ t → Same t b c
  here true  e = subst (λ m → Preset m c) (trans (decided-same i j δ e) u) p
  here false e = tt

fits→ : (n : Nat) (δ : Decisions) (ks : Keys n) (ρ : Bits n) → Fits n δ ks ρ → Consistent n δ ks ρ
fits→ zero    δ _        _       p = tt , tt
fits→ (suc n) δ (i , is) (b , ρ) p = go (decided i δ) refl p
  where
  go : (m : Maybe Bool) → decided i δ ≡ m → FitsC m n δ i is b ρ → (Preset m b × Presets n δ is ρ) × (Alias n i b is ρ × Aliases n is ρ)
  go (just c) e (h , q) = (h , fst r) , decided-alias n i b δ is ρ (trans e (cong just h)) (fst r) , snd r
    where r = fits→ n δ is ρ q
  go nothing  e q       = (tt , snd s) , fst s , snd r
    where
    r = fits→ n ((i , b) ∷ δ) is ρ q
    s = added-out n i b δ is ρ e (fst r)

fits← : (n : Nat) (δ : Decisions) (ks : Keys n) (ρ : Bits n) → Consistent n δ ks ρ → Fits n δ ks ρ
fits← zero    δ _        _       p = tt
fits← (suc n) δ (i , is) (b , ρ) ((h , p) , (a , r)) = go (decided i δ) h
  where
  go : (m : Maybe Bool) → Preset m b → FitsC m n δ i is b ρ
  go (just c) h = h , fits← n δ is ρ (p , r)
  go nothing  h = fits← n ((i , b) ∷ δ) is ρ (added-in n i b δ is ρ a p , r)

fits≅consistent : (n : Nat) (δ : Decisions) (ks : Keys n) (ρ : Bits n) → Fits n δ ks ρ ≅ Consistent n δ ks ρ
fits≅consistent n δ ks ρ = iso (fits→ n δ ks ρ) (fits← n δ ks ρ)
  (λ p → Fits-unique n δ ks ρ _ p) (λ q → Consistent-unique n δ ks ρ _ q)

------------------------------------------------------------------------
-- The two maps between paths and rows, inverse to each other

module _ (n : Nat) (δ : Decisions) (ks : Keys n) (gs : Guards n) where

  result-rows : (g : Bits n → A) (v : A) → Derivation δ (program n ks gs g) v ≅ Σ (Bits n) λ ρ → Consistent n δ ks ρ × (Sat n ρ gs × (g ρ ≡ v))
  result-rows g v = all-paths n δ ks gs g v ∘≅ Σ≅ λ ρ → ×≅ (fits≅consistent n δ ks ρ) id≅

  -- With the row as the label: one path for each consistent row that satisfies, and no other
  row-path : (ρ : Bits n) → Derivation δ (program n ks gs λ ρ → ρ) ρ ≅ Consistent n δ ks ρ × Sat n ρ gs
  row-path ρ = result-rows (λ ρ → ρ) ρ ∘≅ iso
    (λ { (.ρ , c , s , refl) → c , s }) (λ { (c , s) → ρ , c , s , refl }) (λ { (.ρ , c , s , refl) → refl }) (λ _ → refl)

  paths≅rows : Σ (Bits n) (Derivation δ (program n ks gs λ ρ → ρ)) ≅ Σ (Bits n) λ ρ → Consistent n δ ks ρ × Sat n ρ gs
  paths≅rows = Σ≅ row-path

------------------------------------------------------------------------
-- The Boolean test against the propositions, and what `fitting` lists

preset≅ : (m : Maybe Bool) (b : Bool) → (preset m b ≡ true) ≅ Preset m b
preset≅ nothing  b = iso (λ _ → tt) (λ _ → refl) (λ e → unique _≟ᵇ_ refl e) (λ _ → refl)
preset≅ (just c) b = same-bit≅ c b

presets≅ : (n : Nat) (δ : Decisions) (ks : Keys n) (ρ : Bits n) → (presets n δ ks ρ ≡ true) ≅ Presets n δ ks ρ
presets≅ zero    δ _        _       = iso (λ _ → tt) (λ _ → refl) (λ e → unique _≟ᵇ_ refl e) (λ _ → refl)
presets≅ (suc n) δ (i , is) (b , ρ) = and≅ (preset (decided i δ) b) _ ∘≅ ×≅ (preset≅ (decided i δ) b) (presets≅ n δ is ρ)

alias≅ : (n : Nat) (i : ID) (b : Bool) (ks : Keys n) (ρ : Bits n) → (alias n i b ks ρ ≡ true) ≅ Alias n i b ks ρ
alias≅ zero    i b _        _       = iso (λ _ → tt) (λ _ → refl) (λ e → unique _≟ᵇ_ refl e) (λ _ → refl)
alias≅ (suc n) i b (j , js) (c , ρ) = and≅ (same (sameID j i) b c) _ ∘≅ ×≅ (here (sameID j i)) (alias≅ n i b js ρ)
  where
  here : (t : Bool) → (same t b c ≡ true) ≅ Same t b c
  here true  = same-bit≅ b c
  here false = iso (λ _ → tt) (λ _ → refl) (λ e → unique _≟ᵇ_ refl e) (λ _ → refl)

aliases≅ : (n : Nat) (ks : Keys n) (ρ : Bits n) → (aliases n ks ρ ≡ true) ≅ Aliases n ks ρ
aliases≅ zero    _        _       = iso (λ _ → tt) (λ _ → refl) (λ e → unique _≟ᵇ_ refl e) (λ _ → refl)
aliases≅ (suc n) (i , is) (b , ρ) = and≅ (alias n i b is ρ) _ ∘≅ ×≅ (alias≅ n i b is ρ) (aliases≅ n is ρ)

consistent≅ : (n : Nat) (δ : Decisions) (ks : Keys n) (ρ : Bits n) → (consistent n δ ks ρ ≡ true) ≅ Consistent n δ ks ρ
consistent≅ n δ ks ρ = and≅ (presets n δ ks ρ) _ ∘≅ ×≅ (presets≅ n δ ks ρ) (aliases≅ n ks ρ)

-- Each consistent row stands at one place, and no other row does.
fitting-once : (n : Nat) (δ : Decisions) (ks : Keys n) (ρ : Bits n) → ρ ∈ fitting n δ ks ≅ Consistent n δ ks ρ
fitting-once n δ ks ρ = select-in (consistent n δ ks) (rows n) ρ ∘≅ ×≅ (rows-in n ρ) (consistent≅ n δ ks ρ) ∘≅
  iso snd (λ c → tt , c) (λ _ → refl) (λ _ → refl)
