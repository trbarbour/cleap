{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA15B, the link to the search of `Kics.Runtime`. With distinct keys for the bits,
-- it reports the answers of `paths` in the same order, and is cut when a path is stopped.
module CA15B.Link where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime hiding (run ; _≤_)
open import CA15B.Program
open import CA15B.Regions

private variable
  A : Set

Keys : Nat → Set
Keys n = Var n → ID

-- No two bits have the same key.
Distinct : (n : Nat) → Keys n → Set
Distinct n key = (i j : Var n) → sameID (key i) (key j) ≡ true → i ≡ j

tree : (n : Nat) → Keys n → Lazy n A → Tree A
tree n key (leaf a)     = ret a
tree n key dead         = fail
tree n key (read i l r) = choice (key i) (tree n key l) (tree n key r)

-- The search's decisions say the same about the keys as `σ` does about the bits. They may
-- also say something about other keys.
Agree : (n : Nat) → Keys n → Decisions → Partial n → Set
Agree n key δ σ = (i : Var n) → decided (key i) δ ≡ known n i σ

known-none : (n : Nat) (i : Var n) → known n i (none n) ≡ nothing
known-none (suc n) (inl _) = refl
known-none (suc n) (inr i) = known-none n i

agree-none : (n : Nat) (key : Keys n) → Agree n key [] (none n)
agree-none n key i = sym (known-none n i)

private
  same-self : (i : ID) → sameID i i ≡ true
  same-self []          = refl
  same-self (false ∷ i) = same-self i
  same-self (true ∷ i)  = same-self i

  known-put : (n : Nat) (i : Var n) (b : Bool) (σ : Partial n) → known n i (put n i b σ) ≡ just b
  known-put (suc n) (inl _) b σ       = refl
  known-put (suc n) (inr i) b (_ , σ) = known-put n i b σ

  known-other : (n : Nat) (i j : Var n) (b : Bool) (σ : Partial n) → (i ≡ j → ⊥) → known n i (put n j b σ) ≡ known n i σ
  known-other (suc n) (inl tt) (inl tt) b σ       d = ⊥-elim (d refl)
  known-other (suc n) (inl _)  (inr j)  b σ       d = refl
  known-other (suc n) (inr i)  (inl _)  b σ       d = refl
  known-other (suc n) (inr i)  (inr j)  b (_ , σ) d = known-other n i j b σ λ e → d (cong inr e)

agree-put : (n : Nat) (key : Keys n) → Distinct n key → (δ : Decisions) (σ : Partial n) → Agree n key δ σ
          → (j : Var n) (b : Bool) → Agree n key ((key j , b) ∷ δ) (put n j b σ)
agree-put n key d δ σ a j b i with sameID (key i) (key j) | d i j | (λ (e : i ≡ j) → trans (sym (cong (λ k → sameID (key i) (key k)) e)) (same-self (key i)))
... | true  | same | _     = subst (λ k → just b ≡ known n k (put n j b σ)) (sym (same refl)) (sym (known-put n j b σ))
... | false | _    | apart = trans (a i) (sym (known-other n i j b σ λ e → off (apart e)))
  where
  off : false ≡ true → ⊥
  off ()

------------------------------------------------------------------------
-- What the search reports of a path

result : {n : Nat} → Path n A → List A
result (_ , answer a)  = a ∷ []
result (_ , failure)   = []
result (_ , waiting _) = []

state : {n : Nat} → Path n A → Status
state (_ , answer _)  = exhausted
state (_ , failure)   = exhausted
state (_ , waiting _) = cut

states : {n : Nat} → List (Path n A) → Status
states []       = exhausted
states (e ∷ es) = both (state e) (states es)

reported : {n : Nat} → List (Path n A) → Outcome A
reported es = outcome (each es result) (states es)

private
  states-++ : {n : Nat} (es ds : List (Path n A)) → states (es ++ ds) ≡ both (states es) (states ds)
  states-++ []       ds = refl
  states-++ (e ∷ es) ds with state e
  ... | exhausted = states-++ es ds
  ... | cut       = refl

  outcome≡ : {xs ys : List A} {p q : Status} → xs ≡ ys → p ≡ q → outcome xs p ≡ outcome ys q
  outcome≡ refl refl = refl

  join≡ : {o o′ p p′ : Outcome A} → o ≡ o′ → p ≡ p′ → join o p ≡ join o′ p′
  join≡ refl refl = refl

module _ (n : Nat) (key : Keys n) (d : Distinct n key) where

  -- Values, order, repetitions and status, at every fuel
  searched  : (f : Nat) (δ : Decisions) (σ : Partial n) → Agree n key δ σ → (t : Lazy n A)
            → search f δ (tree n key t) ≡ reported (paths n f σ t)
  searchedC : (m : Maybe Bool) (f : Nat) (δ : Decisions) (σ : Partial n) → Agree n key δ σ → (i : Var n) (l r : Lazy n A)
            → searchC m f δ (key i) (tree n key l) (tree n key r) ≡ reported (pathsC m n f σ i l r)
  searched f δ σ a (leaf x)     = refl
  searched f δ σ a dead         = refl
  searched f δ σ a (read i l r) = trans (cong (λ m → searchC m f δ (key i) (tree n key l) (tree n key r)) (a i))
    (searchedC (known n i σ) f δ σ a i l r)
  searchedC (just false) f       δ σ a i l r = searched f δ σ a l
  searchedC (just true)  f       δ σ a i l r = searched f δ σ a r
  searchedC nothing      zero    δ σ a i l r = refl
  searchedC nothing      (suc f) δ σ a i l r = trans
    (join≡ (searched f _ _ (agree-put n key d δ σ a i false) l) (searched f _ _ (agree-put n key d δ σ a i true) r))
    (sym (outcome≡ (each-++ ls _ result) (states-++ ls _)))
    where ls = paths n f (put n i false σ) l

  from-start : (f : Nat) (t : Lazy n A) → search f [] (tree n key t) ≡ reported (paths n f (none n) t)
  from-start f = searched f [] (none n) (agree-none n key)

  -- One unit of fuel for each bit is always enough.
  enough : (f : Nat) → n ≤ f → (t : Lazy n A) → status (search f [] (tree n key t)) ≡ exhausted
  enough f h t = trans (cong status (from-start f t))
    (all (paths n f (none n) t) (ended n f (none n) t (subst (_≤ f) (sym (free-none n)) h)))
    where
    all : (es : List (Path n _)) → ((e : Path n _) → e ∈ es → Ended n (snd e)) → states es ≡ exhausted
    all []                    h = refl
    all ((σ , answer _) ∷ es)  h = all es λ e m → h e (inr m)
    all ((σ , failure) ∷ es)   h = all es λ e m → h e (inr m)
    all ((σ , waiting u) ∷ es) h = ⊥-elim (h _ (inl refl))
