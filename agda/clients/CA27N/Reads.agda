{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27N, the names that the making of a record reads. A name counts at the moment when the
-- caller's decisions are asked about it: on the way there it wasn't decided by the search itself.
-- Two histories that answer alike on these names get the same record. What else they
-- hold, and in which order, doesn't matter. The names on a side that a decision closes aren't read.
module CA27N.Reads where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime
open import Kics.Supplies using (_occurs-in_)
open import Link.States using (sameID-true)
open import CA13I.Keys using (known)
open import CA20L.Priced

private variable
  B X : Set

------------------------------------------------------------------------
-- Which names

add  : ID → List ID → List ID
addB : Bool → ID → List ID → List ID
add i ks = addB (known i ks) i ks
addB true  i ks = ks
addB false i ks = i ∷ ks

-- `own` is what the making has decided itself, and `ε` the history that it starts from.
meets  : Nat → (own ε : Decisions) → Tree B → List ID → List ID
meetsO : Maybe Bool → Nat → (own ε : Decisions) → ID → Tree B → Tree B → List ID → List ID
meetsC : Maybe Bool → Nat → (own ε : Decisions) → ID → Tree B → Tree B → List ID → List ID
meets n own ε (ret _)        ks = ks
meets n own ε (choice i l r) ks = meetsO (decided i own) n own ε i l r ks
meets n own ε fail           ks = ks
meetsO (just false) n own ε i l r ks = meets n own ε l ks
meetsO (just true)  n own ε i l r ks = meets n own ε r ks
meetsO nothing      n own ε i l r ks = meetsC (decided i ε) n own ε i l r (add i ks)
meetsC (just false) n       own ε i l r ks = meets n own ε l ks
meetsC (just true)  n       own ε i l r ks = meets n own ε r ks
meetsC nothing      zero    own ε i l r ks = ks
meetsC nothing      (suc n) own ε i l r ks = meets n ((i , true) ∷ own) ε r (meets n ((i , false) ∷ own) ε l ks)

------------------------------------------------------------------------
-- Two histories on some names

All : (ID → Set) → List ID → Set
All P []       = ⊤
All P (i ∷ ks) = P i × All P ks

Alike : Decisions → Decisions → ID → Set
Alike ε₁ ε₂ i = decided i ε₁ ≡ decided i ε₂

all-known : {P : ID → Set} (i : ID) (ks : List ID) → known i ks ≡ true → All P ks → P i
all-known i [] ()
all-known {P} i (k ∷ ks) e (p , ps) = by (sameID i k) refl e
  where
  by : (c : Bool) → sameID i k ≡ c → (c || known i ks) ≡ true → P i
  by true  q _ = subst P (sym (sameID-true i k q)) p
  by false _ e = all-known i ks e ps

private
  added : {P : ID → Set} (i : ID) (ks : List ID) → All P (add i ks) → P i × All P ks
  added {P} i ks = by (known i ks) refl
    where
    by : (c : Bool) → known i ks ≡ c → All P (addB c i ks) → P i × All P ks
    by true  e ps = all-known i ks e ps , ps
    by false e ps = ps

  to-add : {P : ID → Set} (i : ID) (ks : List ID) → P i → All P ks → All P (add i ks)
  to-add {P} i ks p ps = by (known i ks)
    where
    by : (c : Bool) → All P (addB c i ks)
    by true  = ps
    by false = p , ps

  first-of : Maybe Bool → Maybe Bool → Maybe Bool
  first-of (just b) _ = just b
  first-of nothing  m = m

  decided-++ : (i : ID) (own ε : Decisions) → decided i (own ++ ε) ≡ first-of (decided i own) (decided i ε)
  decided-++ i []              ε = refl
  decided-++ i ((j , b) ∷ own) ε with sameID i j
  ... | true  = refl
  ... | false = decided-++ i own ε

  both-sides : {a b c d : Priced X} → a ≡ c → b ≡ d → beside a b ≡ beside c d
  both-sides refl refl = refl

------------------------------------------------------------------------
-- The record is the same if they agree on what was read under the first one.

module _ (f : Decisions → B → X) (ε₁ ε₂ : Decisions) where

  read-same  : (t : Tree B) (n k : Nat) (o own : Decisions) (ks : List ID) → All (Alike ε₁ ε₂) (meets n own ε₁ t ks)
             → All (Alike ε₁ ε₂) ks × (gather f n k o (own ++ ε₁) t ≡ gather f n k o (own ++ ε₂) t)
  read-sameO : (d : Maybe Bool) (n k : Nat) (o own : Decisions) (i : ID) (l r : Tree B) (ks : List ID) → All (Alike ε₁ ε₂) (meetsO d n own ε₁ i l r ks)
             → All (Alike ε₁ ε₂) ks × (gatherC f (first-of d (decided i ε₁)) n k o (own ++ ε₁) i l r ≡ gatherC f (first-of d (decided i ε₂)) n k o (own ++ ε₂) i l r)
  read-sameC : (d : Maybe Bool) (n k : Nat) (o own : Decisions) (i : ID) (l r : Tree B) (ks : List ID) → All (Alike ε₁ ε₂) (meetsC d n own ε₁ i l r ks)
             → All (Alike ε₁ ε₂) ks × (gatherC f d n k o (own ++ ε₁) i l r ≡ gatherC f d n k o (own ++ ε₂) i l r)
  read-same (ret _)        n k o own ks a = a , refl
  read-same (choice i l r) n k o own ks a =
    let b , e = read-sameO (decided i own) n k o own i l r ks a
    in b , trans (cong (λ d → gatherC f d n k o (own ++ ε₁) i l r) (decided-++ i own ε₁)) (trans e (cong (λ d → gatherC f d n k o (own ++ ε₂) i l r) (sym (decided-++ i own ε₂))))
  read-same fail           n k o own ks a = a , refl
  read-sameO (just false) n k o own i l r ks a = read-same l n k o own ks a
  read-sameO (just true)  n k o own i l r ks a = read-same r n k o own ks a
  read-sameO nothing      n k o own i l r ks a =
    let b , e = read-sameC (decided i ε₁) n k o own i l r (add i ks) a
        p , c = added i ks b
    in c , trans e (cong (λ d → gatherC f d n k o (own ++ ε₂) i l r) p)
  read-sameC (just false) n       k o own i l r ks a = read-same l n k o own ks a
  read-sameC (just true)  n       k o own i l r ks a = read-same r n k o own ks a
  read-sameC nothing      zero    k o own i l r ks a = a , refl
  read-sameC nothing      (suc n) k o own i l r ks a =
    let b , e′ = read-same r n (suc k) ((i , true) ∷ o) ((i , true) ∷ own) _ a
        c , e  = read-same l n (suc k) ((i , false) ∷ o) ((i , false) ∷ own) ks b
    in c , both-sides e e′

------------------------------------------------------------------------
-- No other names than those of the tree are read. So a list of all its names is a key as well.

module _ {P : ID → Set} where

  only-its  : (t : Tree B) → ((i : ID) → i occurs-in t → P i) → (n : Nat) (own ε : Decisions) (ks : List ID) → All P ks → All P (meets n own ε t ks)
  only-itsO : (d : Maybe Bool) (i : ID) (l r : Tree B) → ((j : ID) → j occurs-in choice i l r → P j) → (n : Nat) (own ε : Decisions) (ks : List ID) → All P ks → All P (meetsO d n own ε i l r ks)
  only-itsC : (d : Maybe Bool) (i : ID) (l r : Tree B) → ((j : ID) → j occurs-in choice i l r → P j) → (n : Nat) (own ε : Decisions) (ks : List ID) → All P ks → All P (meetsC d n own ε i l r ks)
  only-its (ret _)        p n own ε ks a = a
  only-its (choice i l r) p n own ε ks a = only-itsO (decided i own) i l r p n own ε ks a
  only-its fail           p n own ε ks a = a
  only-itsO (just false) i l r p n own ε ks a = only-its l (λ j o → p j (inr (inl o))) n own ε ks a
  only-itsO (just true)  i l r p n own ε ks a = only-its r (λ j o → p j (inr (inr o))) n own ε ks a
  only-itsO nothing      i l r p n own ε ks a = only-itsC (decided i ε) i l r p n own ε (add i ks) (to-add i ks (p i (inl refl)) a)
  only-itsC (just false) i l r p n       own ε ks a = only-its l (λ j o → p j (inr (inl o))) n own ε ks a
  only-itsC (just true)  i l r p n       own ε ks a = only-its r (λ j o → p j (inr (inr o))) n own ε ks a
  only-itsC nothing      i l r p zero    own ε ks a = a
  only-itsC nothing      i l r p (suc n) own ε ks a = only-its r (λ j o → p j (inr (inr o))) n _ ε _ (only-its l (λ j o → p j (inr (inl o))) n _ ε ks a)

------------------------------------------------------------------------
-- Which names must be answered alike, for a fuel and a history

Names : Set
Names = Nat → Decisions → List ID

as-read : Tree B → Names
as-read u n ε = meets n [] ε u []

Sufficient : (Decisions → B → X) → Tree B → Names → Set
Sufficient f u names = (n : Nat) (ε₁ ε₂ : Decisions) → All (Alike ε₁ ε₂) (names n ε₁) → gather f n 0 [] ε₁ u ≡ gather f n 0 [] ε₂ u

as-read-enough : (f : Decisions → B → X) (u : Tree B) → Sufficient f u (as-read u)
as-read-enough f u n ε₁ ε₂ a = snd (read-same f ε₁ ε₂ u n 0 [] [] [] a)

-- Histories that agree on all names agree on those that are read, and not the other way round (Controls).
module _ (u : Tree B) (ks : List ID) (all : (i : ID) → i occurs-in u → known i ks ≡ true) where

  all-has-read : (n : Nat) (ε₁ ε₂ : Decisions) → All (Alike ε₁ ε₂) ks → All (Alike ε₁ ε₂) (as-read u n ε₁)
  all-has-read n ε₁ ε₂ a = only-its u (λ i o → all-known i ks (all i o) a) n [] ε₁ [] tt

  all-enough : (f : Decisions → B → X) → Sufficient f u (λ _ _ → ks)
  all-enough f n ε₁ ε₂ a = as-read-enough f u n ε₁ ε₂ (all-has-read n ε₁ ε₂ a)
