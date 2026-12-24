{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA9B. Each store keeps the contract. Lists and tables need nothing of the
-- keys but the decision; rows need their list of keys to be complete.
module CA9B.Laws where

open import Kics.Base
open import CA9B.Keys
open import CA9B.Contract
open import CA9B.Stores

-- A decision with a known answer.
pick-yes : {A B : Set} (d : Dec A) {t e : B} → A → pick d t e ≡ t
pick-yes (yes _) a = refl
pick-yes (no ¬a) a = ⊥-elim (¬a a)

pick-no : {A B : Set} (d : Dec A) {t e : B} → (A → ⊥) → pick d t e ≡ e
pick-no (yes a) ¬a = ⊥-elim (¬a a)
pick-no (no _)  ¬a = refl

module _ {K V : Set} (_≟_ : Decides K) where

  lists-lawful : Lawful (lists _≟_ V)
  lists-lawful = record
    { empties = λ _ → refl
    ; same    = λ k v s → pick-yes (k ≟ k) refl
    ; others  = λ k v s j k≢j → pick-no (k ≟ j) k≢j
    }

  tables-lawful : Lawful (tables _≟_ V)
  tables-lawful = record
    { empties = λ _ → refl
    ; same    = λ k v t → pick-yes (k ≟ k) refl
    ; others  = λ k v t j k≢j → pick-no (k ≟ j) k≢j
    }

  blank-cell : (ks : List K) (j : K) → cell {V = V} _≟_ ks (blank ks) j ≡ nothing
  blank-cell []       j = refl
  blank-cell (k ∷ ks) j with k ≟ j
  ... | yes _ = refl
  ... | no _  = blank-cell ks j

  write-same : (ks : List K) (j : K) (v : V) (r : Row V ks) → j ∈ ks → cell _≟_ ks (overwrite _≟_ ks j v r) j ≡ just v
  write-same (k ∷ ks) j v (m , r) j∈ with k ≟ j
  write-same (k ∷ ks) j v (m , r) j∈       | yes k≡j = refl
  write-same (k ∷ ks) j v (m , r) (inl k≡j) | no k≢j = ⊥-elim (k≢j k≡j)
  write-same (k ∷ ks) j v (m , r) (inr j∈)  | no k≢j = write-same ks j v r j∈

  write-others : (ks : List K) (j : K) (v : V) (r : Row V ks) (i : K) → (j ≡ i → ⊥)
               → cell _≟_ ks (overwrite _≟_ ks j v r) i ≡ cell _≟_ ks r i
  write-others []       j v r       i j≢i = refl
  write-others (k ∷ ks) j v (m , r) i j≢i with k ≟ j
  ... | yes refl rewrite pick-no (k ≟ i) {just v} {cell _≟_ ks r i} j≢i | pick-no (k ≟ i) {m} {cell _≟_ ks r i} j≢i = refl
  ... | no _ with k ≟ i
  ...   | yes _ = refl
  ...   | no _  = write-others ks j v r i j≢i

  rows-lawful : (e : Enumeration K) → Lawful (rows _≟_ (Enumeration.keys e) V)
  rows-lawful e = record
    { empties = blank-cell keys
    ; same    = λ k v r → write-same keys k v r (covers k)
    ; others  = write-others keys
    }
    where open Enumeration e
