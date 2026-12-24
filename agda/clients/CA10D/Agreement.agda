{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10D, the theorem: with a trie the search returns the same outcome as with
-- the list. The same answers in the same order, and the same status, for every tree
-- and every fuel, so also where it is cut.
module CA10D.Agreement where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime
open import CA10D.Trie

-- What a new entry changes, by the runtime's own test of identities. No premise on
-- the keys: one may be empty, or begin the other.
newest : {V : Set} → Bool → V → Maybe V → Maybe V
newest true  v old = just v
newest false v old = old

at-put : {V : Set} (i : ID) (v : V) (t : Trie V) (j : ID) → at (put i v t) j ≡ newest (sameID j i) v (at t j)
at-put []          v leaf         []          = refl
at-put []          v leaf         (false ∷ j) = refl
at-put []          v leaf         (true ∷ j)  = refl
at-put []          v (node _ _ _) []          = refl
at-put []          v (node _ _ _) (false ∷ j) = refl
at-put []          v (node _ _ _) (true ∷ j)  = refl
at-put (false ∷ i) v leaf         []          = refl
at-put (false ∷ i) v leaf         (false ∷ j) = at-put i v leaf j
at-put (false ∷ i) v leaf         (true ∷ j)  = refl
at-put (false ∷ i) v (node _ _ _) []          = refl
at-put (false ∷ i) v (node _ l _) (false ∷ j) = at-put i v l j
at-put (false ∷ i) v (node _ _ _) (true ∷ j)  = refl
at-put (true ∷ i)  v leaf         []          = refl
at-put (true ∷ i)  v leaf         (false ∷ j) = refl
at-put (true ∷ i)  v leaf         (true ∷ j)  = at-put i v leaf j
at-put (true ∷ i)  v (node _ _ _) []          = refl
at-put (true ∷ i)  v (node _ _ _) (false ∷ j) = refl
at-put (true ∷ i)  v (node _ _ r) (true ∷ j)  = at-put i v r j

decided-newest : (i : ID) (b : Bool) (δ : Decisions) (j : ID) → decided j ((i , b) ∷ δ) ≡ newest (sameID j i) b (decided j δ)
decided-newest i b δ j with sameID j i
... | true  = refl
... | false = refl

------------------------------------------------------------------------
-- States are related when all lookups are equal

infix 4 _≃_
_≃_ : Trie Bool → Decisions → Set
t ≃ δ = (j : ID) → at t j ≡ decided j δ

start : leaf ≃ []
start j = refl

-- One decision more, on both sides.
extend : {t : Trie Bool} {δ : Decisions} → t ≃ δ → (i : ID) (b : Bool) → put i b t ≃ ((i , b) ∷ δ)
extend {t} {δ} s i b j =
  trans (at-put i b t j) (trans (cong (newest (sameID j i) b) (s j)) (sym (decided-newest i b δ j)))

-- At a choice that is still open: each side has its own successor, related to the
-- list's for that side. Both come from the parent's relation, and neither from the other.
left-successor : {t : Trie Bool} {δ : Decisions} → t ≃ δ → (i : ID) → put i false t ≃ ((i , false) ∷ δ)
left-successor s i = extend s i false

right-successor : {t : Trie Bool} {δ : Decisions} → t ≃ δ → (i : ID) → put i true t ≃ ((i , true) ∷ δ)
right-successor s i = extend s i true

------------------------------------------------------------------------
-- Equal outcomes

agrees  : {A : Set} (n : Nat) {t : Trie Bool} {δ : Decisions} → t ≃ δ → (x : Tree A) → searchFrom n t x ≡ search n δ x
agreesC : {A : Set} (m : Maybe Bool) (n : Nat) {t : Trie Bool} {δ : Decisions} → t ≃ δ → (i : ID) (l r : Tree A)
        → searchFromC m n t i l r ≡ searchC m n δ i l r
agrees n s (ret v) = refl
agrees n s fail    = refl
agrees n {t} {δ} s (choice i l r) =
  trans (cong (λ m → searchFromC m n t i l r) (s i)) (agreesC (decided i δ) n s i l r)
agreesC (just false) n       s i l r = agrees n s l
agreesC (just true)  n       s i l r = agrees n s r
agreesC nothing      zero    s i l r = refl
agreesC nothing      (suc n) s i l r = both-sides (agrees n (left-successor s i) l) (agrees n (right-successor s i) r)
  where
  both-sides : {A : Set} {a b c d : Outcome A} → a ≡ b → c ≡ d → join a c ≡ join b d
  both-sides refl refl = refl

same-outcome : {A : Set} (n : Nat) (x : Tree A) → searchᵗ n x ≡ search n [] x
same-outcome n = agrees n start
