{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26D, the exhaustive way, which is the specification: list the solutions of the block,
-- show the chosen positions of each, and keep each tuple once.
module CA26D.Listed where

open import Kics.Base
open import Kics.Bag using (Dec ; yes ; no ; Discrete ; unique ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (Decisions)
open import CA13H.Language using (Val ; _⇔_)
open import CA14C.Program using (Keys ; Guards ; map)
open import CA15C.Finite using (Once ; val-discrete ; inl≢inr)
open import CA19B.Told using (solved)
open import CA26D.Count using (Chosen ; shown)

------------------------------------------------------------------------
-- 1. Each element once. Of equal ones the last is kept.

module _ {A : Set} (_≟_ : Discrete A) where

  found : (a : A) (xs : List A) → Dec (a ∈ xs)
  found a []       = no λ ()
  found a (x ∷ xs) = here (x ≟ a) (found a xs)
    where
    here : Dec (x ≡ a) → Dec (a ∈ xs) → Dec (a ∈ (x ∷ xs))
    here (yes e) _       = yes (inl e)
    here (no _)  (yes m) = yes (inr m)
    here (no f)  (no g)  = no λ { (inl e) → f e ; (inr m) → g m }

  if-new : {P : Set} → Dec P → A → List A → List A
  if-new (yes _) x xs = xs
  if-new (no _)  x xs = x ∷ xs

  -- The rest is an argument, so that compiled code makes it once.
  put-new : A → List A → List A
  put-new x xs = if-new (found x xs) x xs

  once-each : List A → List A
  once-each []       = []
  once-each (x ∷ xs) = put-new x (once-each xs)

  same-members : (xs : List A) (a : A) → a ∈ once-each xs ⇔ a ∈ xs
  same-members []       a = (λ m → m) , λ m → m
  same-members (x ∷ xs) a = by (found x (once-each xs))
    where
    rest = same-members xs a
    by : (d : Dec (x ∈ once-each xs)) → a ∈ if-new d x (once-each xs) ⇔ a ∈ (x ∷ xs)
    by (yes i) = (λ m → inr (fst rest m)) , λ { (inl e) → subst (_∈ once-each xs) e i ; (inr m) → snd rest m }
    by (no _)  = (λ { (inl e) → inl e ; (inr m) → inr (fst rest m) }) , λ { (inl e) → inl e ; (inr m) → inr (snd rest m) }

  is-once : (xs : List A) → Once (once-each xs)
  is-once (x ∷ xs) = by (found x (once-each xs))
    where
    by : (d : Dec (x ∈ once-each xs)) → Once (if-new d x (once-each xs))
    by (yes _) = is-once xs
    by (no n)  a (inl p) (inl q) = cong inl (unique _≟_ p q)
    by (no n)  a (inl p) (inr m) = ⊥-elim (n (subst (_∈ once-each xs) (sym p) m))
    by (no n)  a (inr m) (inl p) = ⊥-elim (n (subst (_∈ once-each xs) (sym p) m))
    by (no n)  a (inr m) (inr l) = cong inr (is-once xs a m l)
  is-once [] a ()

------------------------------------------------------------------------
-- 2. The tuples of a block

all-shown : (n j : Nat) → Chosen n j → Decisions → Keys n → Guards n → List (Val j)
all-shown n j s δ ks gs = map (shown n j s) (solved n δ ks gs)

different : (n j : Nat) → Chosen n j → Decisions → Keys n → Guards n → List (Val j)
different n j s δ ks gs = once-each (val-discrete j) (all-shown n j s δ ks gs)
