{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18D, what a vector of keys asks of a row when keys may be repeated and may have
-- been decided before. The row keeps one bit for each POSITION. No search is here.
module CA18D.Word where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (ID ; Decisions ; sameID ; decided)
open import CA14C.Program

------------------------------------------------------------------------
-- Consistent rows. The two demands are products over the positions, and neither one
-- changes the decisions on its way.

-- What was decided before, at one position
Preset : Maybe Bool → Bool → Set
Preset nothing  b = ⊤
Preset (just c) b = c ≡ b

Presets : (n : Nat) → Decisions → Keys n → Bits n → Set
Presets zero    δ _        _       = ⊤
Presets (suc n) δ (i , is) (b , ρ) = Preset (decided i δ) b × Presets n δ is ρ

-- A later position with the key `i` has the bit `b`.
Same : Bool → Bool → Bool → Set
Same true  b c = b ≡ c
Same false b c = ⊤

Alias : (n : Nat) → ID → Bool → Keys n → Bits n → Set
Alias zero    i b _        _       = ⊤
Alias (suc n) i b (j , js) (c , ρ) = Same (sameID j i) b c × Alias n i b js ρ

Aliases : (n : Nat) → Keys n → Bits n → Set
Aliases zero    _        _       = ⊤
Aliases (suc n) (i , is) (b , ρ) = Alias n i b is ρ × Aliases n is ρ

Consistent : (n : Nat) → Decisions → Keys n → Bits n → Set
Consistent n δ ks ρ = Presets n δ ks ρ × Aliases n ks ρ

------------------------------------------------------------------------
-- The same as a test, and the consistent rows in the order of all rows

preset : Maybe Bool → Bool → Bool
preset nothing  b = true
preset (just c) b = same-bit c b

presets : (n : Nat) → Decisions → Keys n → Bits n → Bool
presets zero    δ _        _       = true
presets (suc n) δ (i , is) (b , ρ) = preset (decided i δ) b && presets n δ is ρ

same : Bool → Bool → Bool → Bool
same true  b c = same-bit b c
same false b c = true

alias : (n : Nat) → ID → Bool → Keys n → Bits n → Bool
alias zero    i b _        _       = true
alias (suc n) i b (j , js) (c , ρ) = same (sameID j i) b c && alias n i b js ρ

aliases : (n : Nat) → Keys n → Bits n → Bool
aliases zero    _        _       = true
aliases (suc n) (i , is) (b , ρ) = alias n i b is ρ && aliases n is ρ

consistent : (n : Nat) → Decisions → Keys n → Bits n → Bool
consistent n δ ks ρ = presets n δ ks ρ && aliases n ks ρ

-- All rows, `false` first, without the inconsistent ones: lexicographic by position.
fitting : (n : Nat) → Decisions → Keys n → List (Bits n)
fitting n δ ks = select (consistent n δ ks) (rows n)

------------------------------------------------------------------------
-- The different keys that are open at the start, in the order in which they come first.
-- `shut` says which keys no longer cost anything.

known : Maybe Bool → Bool
known nothing  = false
known (just _) = true

shut : Decisions → ID → Bool
shut δ i = known (decided i δ)

open-keys  : (n : Nat) → (ID → Bool) → Keys n → List ID
open-keysC : Bool → (n : Nat) → (ID → Bool) → ID → Keys n → List ID
open-keys zero    s _        = []
open-keys (suc n) s (i , is) = open-keysC (s i) n s i is
open-keysC true  n s i is = open-keys n s is
open-keysC false n s i is = i ∷ open-keys n (λ j → sameID j i || s j) is

length : {A : Set} → List A → Nat
length []       = zero
length (_ ∷ xs) = suc (length xs)

-- The price of the draws
need : (n : Nat) → Decisions → Keys n → Nat
need n δ ks = length (open-keys n (shut δ) ks)

-- Only the values of `s` matter.
open-keys-cong : (n : Nat) (s t : ID → Bool) → ((j : ID) → s j ≡ t j) → (ks : Keys n) → open-keys n s ks ≡ open-keys n t ks
open-keys-cong zero    s t e _        = refl
open-keys-cong (suc n) s t e (i , is) = trans (cong (λ b → open-keysC b n s i is) (e i)) (go (t i))
  where
  go : (b : Bool) → open-keysC b n s i is ≡ open-keysC b n t i is
  go true  = open-keys-cong n s t e is
  go false = cong (i ∷_) (open-keys-cong n _ _ (λ j → cong (sameID j i ||_) (e j)) is)

shut-more : (i : ID) (b : Bool) (δ : Decisions) (j : ID) → shut ((i , b) ∷ δ) j ≡ (sameID j i || shut δ j)
shut-more i b δ j with sameID j i
... | true  = refl
... | false = refl

------------------------------------------------------------------------
-- What `open-keys` lists: each open key of the vector, once, and nothing else

sameID-self : (i : ID) → sameID i i ≡ true
sameID-self []          = refl
sameID-self (false ∷ i) = sameID-self i
sameID-self (true ∷ i)  = sameID-self i

sameID-sound : (i j : ID) → sameID i j ≡ true → i ≡ j
sameID-sound []          []          e = refl
sameID-sound (false ∷ i) (false ∷ j) e = cong (false ∷_) (sameID-sound i j e)
sameID-sound (true ∷ i)  (true ∷ j)  e = cong (true ∷_) (sameID-sound i j e)
sameID-sound []          (_ ∷ _)     ()
sameID-sound (false ∷ i) []          ()
sameID-sound (true ∷ i)  []          ()
sameID-sound (false ∷ i) (true ∷ j)  ()
sameID-sound (true ∷ i)  (false ∷ j) ()

key-at : (n : Nat) → Keys n → Var n → ID
key-at (suc n) (i , is) (inl _) = i
key-at (suc n) (i , is) (inr x) = key-at n is x

private
  true≢false : true ≡ false → ⊥
  true≢false ()

  neither : (p q : Bool) → (p || q) ≡ false → (p ≡ false) × (q ≡ false)
  neither false q e = refl , e

-- Every member is open and is the key of some position.
listed-open : (n : Nat) (s : ID → Bool) (ks : Keys n) (i : ID) → i ∈ open-keys n s ks → (s i ≡ false) × Σ (Var n) λ x → key-at n ks x ≡ i
listed-open (suc n) s (k , ks) i m = go (s k) refl m
  where
  later : (t : ID → Bool) → i ∈ open-keys n t ks → (t i ≡ false) × Σ (Var (suc n)) λ x → key-at (suc n) (k , ks) x ≡ i
  later t m = fst (listed-open n t ks i m) , inr (fst (snd (listed-open n t ks i m))) , snd (snd (listed-open n t ks i m))
  go : (b : Bool) → s k ≡ b → i ∈ open-keysC b n s k ks → (s i ≡ false) × Σ (Var (suc n)) λ x → key-at (suc n) (k , ks) x ≡ i
  go true  e m          = later s m
  go false e (inl h)    = subst (λ j → s j ≡ false) h e , inl tt , h
  go false e (inr m)    = snd (neither (sameID i k) (s i) (fst (later _ m))) , snd (later _ m)

-- Every open key of a position is a member.
open-listed : (n : Nat) (s : ID → Bool) (ks : Keys n) (x : Var n) → s (key-at n ks x) ≡ false → key-at n ks x ∈ open-keys n s ks
open-listed (suc n) s (k , ks) x e = go (s k) refl x e
  where
  go : (b : Bool) → s k ≡ b → (x : Var (suc n)) → s (key-at (suc n) (k , ks) x) ≡ false → key-at (suc n) (k , ks) x ∈ open-keysC b n s k ks
  go true  h (inl _) e = ⊥-elim (true≢false (trans (sym h) e))
  go true  h (inr x) e = open-listed n s ks x e
  go false h (inl _) e = inl refl
  go false h (inr x) e = there (sameID (key-at n ks x) k) refl
    where
    there : (b : Bool) → sameID (key-at n ks x) k ≡ b → key-at n ks x ∈ (k ∷ open-keys n (λ j → sameID j k || s j) ks)
    there true  q = inl (sym (sameID-sound (key-at n ks x) k q))
    there false q = inr (open-listed n _ ks x (trans (cong (_|| s (key-at n ks x)) q) e))

-- No member comes twice.
Once : List ID → Set
Once []       = ⊤
Once (i ∷ is) = (i ∈ is → ⊥) × Once is

listed-once : (n : Nat) (s : ID → Bool) (ks : Keys n) → Once (open-keys n s ks)
listed-once zero    s _        = tt
listed-once (suc n) s (k , ks) = go (s k)
  where
  go : (b : Bool) → Once (open-keysC b n s k ks)
  go true  = listed-once n s ks
  go false = (λ m → true≢false (trans (sym (sameID-self k)) (fst (neither (sameID k k) (s k) (fst (listed-open n _ ks k m)))))) , listed-once n _ ks
