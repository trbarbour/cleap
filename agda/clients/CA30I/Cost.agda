{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30I, the steps along names that the history costs, as CA27D and CA29C count them: a step
-- compares or copies one bit. An index made anew for each block writes every decision on the way to
-- it. An index that is handed down writes each decision once, however many blocks lie behind it.
-- These count the definitions with every write made. A lazy program may do less.
module CA30I.Cost where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (ID ; Decisions ; decided ; _≤_ ; ≤-refl ; ≤-suc)
open import CA10C.Polynomials using (+-zero ; +-assoc ; +-comm)
open import CA10E.Budgets using (≤-trans)
open import CA11C.Compressed using (Trie ; leaf ; node ; at ; put ; Meet ; same ; beyond ; inside ; apart ; meet)
open import CA11C.Size using (+-mono)
open import CA14C.Program using (bit)
open import CA19B.Plan using (Plan ; block ; split)
open import CA27D.Cost using (meets ; compared ; comparedM ; copied ; copiedM ; written ; written-≤ ; asking ; writing)
open import CA27D.Index using (decisions)
open import CA29C.Cost using (opening ; twice-long)
open import CA30I.Exact using (known-right ; same-index)
open import CA30I.Known

private variable
  A B : Set

------------------------------------------------------------------------
-- 1. Counts. Both ways ask the same questions inside a block and write the same new names there.

-- To make the index of these decisions
making : Decisions → Nat
making []            = 0
making ((i , _) ∷ δ) = written (known δ) i + making δ

-- Anew for each block that can be entered
rebuilding  : Decisions → Plan A → Nat
rebuildingC : Maybe Bool → Decisions → ID → Plan A → Plan A → Nat
rebuilding δ (block _ _ _ _) = making δ
rebuilding δ (split i p q)   = rebuildingC (decided i δ) δ i p q
rebuildingC (just false) δ i p q = rebuilding δ p
rebuildingC (just true)  δ i p q = rebuilding δ q
rebuildingC nothing      δ i p q = rebuilding ((i , false) ∷ δ) p + rebuilding ((i , true) ∷ δ) q

-- Handed down: the two writes at each open split
extending  : Trie Bool → Plan A → Nat
extendingC : Maybe Bool → Trie Bool → ID → Plan A → Plan A → Nat
extending T (block _ _ _ _) = 0
extending T (split i p q)   = extendingC (at T i) T i p q
extendingC (just false) T i p q = extending T p
extendingC (just true)  T i p q = extending T q
extendingC nothing      T i p q = (written T i + extending (put i false T) p) + (written T i + extending (put i true T) q)

-- The questions at the splits, one for each split that is reached
splitting  : Trie Bool → Plan A → Nat
splittingC : Maybe Bool → Trie Bool → ID → Plan A → Plan A → Nat
splitting T (block _ _ _ _) = 0
splitting T (split i p q)   = compared T i + splittingC (at T i) T i p q
splittingC (just false) T i p q = splitting T p
splittingC (just true)  T i p q = splitting T q
splittingC nothing      T i p q = splitting (put i false T) p + splitting (put i true T) q

-- The questions and writes inside the blocks
inner  : Decisions → Plan A → Nat
innerC : Maybe Bool → Decisions → ID → Plan A → Plan A → Nat
inner δ (block n ks _ _) = asking n δ ks + writing n δ ks
inner δ (split i p q)    = innerC (decided i δ) δ i p q
innerC (just false) δ i p q = inner δ p
innerC (just true)  δ i p q = inner δ q
innerC nothing      δ i p q = inner ((i , false) ∷ δ) p + inner ((i , true) ∷ δ) q

private
  more : (a b c : Nat) → c ≤ b → c ≤ a + b
  more zero    b c h = h
  more (suc a) b c h = ≤-suc c (a + b) (more a b c h)

  two : {a b c d : Nat} → a ≡ b → c ≡ d → a + c ≡ b + d
  two refl refl = refl

------------------------------------------------------------------------
-- 2. `making` is CA29C's `opening`: other values cost nothing.

written-retyped : (f : A → B) (T : Trie A) (i : ID) → written (retyped f T) i ≡ written T i
written-retyped f T i = two (go-compared T i) (go-copied T i)
  where
  go-compared : (T : Trie _) (i : ID) → compared (retyped f T) i ≡ compared T i
  go-compared leaf           i = refl
  go-compared (node w m l r) i = cong (meets w i +_) (by (meet w i))
    where
    by : (M : Meet) → comparedM M (retyped f l) (retyped f r) ≡ comparedM M l r
    by same             = refl
    by (beyond false j) = go-compared l j
    by (beyond true j)  = go-compared r j
    by (inside _ _)     = refl
    by (apart _ _ _)    = refl
  go-copied : (T : Trie _) (i : ID) → copied (retyped f T) i ≡ copied T i
  go-copied leaf           i = refl
  go-copied (node w m l r) i = by (meet w i)
    where
    by : (M : Meet) → copiedM M w i (retyped f l) (retyped f r) ≡ copiedM M w i l r
    by same             = refl
    by (beyond false j) = go-copied l j
    by (beyond true j)  = go-copied r j
    by (inside _ _)     = refl
    by (apart _ _ _)    = refl

making-opening : {m : Nat} (δ : Decisions) → opening {m} δ ≡ making δ
making-opening []                = refl
making-opening {m} ((i , b) ∷ δ) = two (trans (cong (λ T → written T i) (sym (same-index {m} δ))) (written-retyped bit (known δ) i)) (making-opening {m} δ)

------------------------------------------------------------------------
-- 3. HANDING DOWN NEVER WRITES MORE, for any plan and any earlier decisions.

handed-down-≤ : (δ : Decisions) (p : Plan A) → making δ + extending (known δ) p ≤ rebuilding δ p
handed-down-≤ δ (block _ _ _ _) = subst (_≤ making δ) (sym (+-zero (making δ))) (≤-refl (making δ))
handed-down-≤ δ (split i p q)   = subst (λ d → making δ + extendingC d (known δ) i p q ≤ rebuildingC (decided i δ) δ i p q) (sym (known-right δ i)) (go (decided i δ))
  where
  O = making δ
  w = written (known δ) i
  P = extending (put i false (known δ)) p
  Q = extending (put i true (known δ)) q
  go : (d : Maybe Bool) → O + extendingC d (known δ) i p q ≤ rebuildingC d δ i p q
  go (just false) = handed-down-≤ δ p
  go (just true)  = handed-down-≤ δ q
  go nothing      = ≤-trans (O + ((w + P) + (w + Q))) (((w + O) + P) + ((w + O) + Q)) _
    (subst (_≤ ((w + O) + P) + ((w + O) + Q)) (+-assoc O (w + P) (w + Q)) (+-mono (O + (w + P)) ((w + O) + P) (w + Q) ((w + O) + Q) (first O w P) (second O w Q)))
    (+-mono ((w + O) + P) _ ((w + O) + Q) _ (handed-down-≤ ((i , false) ∷ δ) p) (handed-down-≤ ((i , true) ∷ δ) q))
    where
    first : (a b c : Nat) → a + (b + c) ≤ (b + a) + c
    first a b c = subst (_≤ (b + a) + c) (trans (cong (_+ c) (+-comm b a)) (+-assoc a b c)) (≤-refl ((b + a) + c))
    second : (a b c : Nat) → b + c ≤ (b + a) + c
    second a b c = subst (b + c ≤_) (sym (+-assoc b a c)) (+-mono b b c (a + c) (≤-refl b) (more a c c (≤-refl c)))

-- What it writes depends on the names at the splits only, and not on how deep they are.
at-splits : Plan A → Nat
at-splits (block _ _ _ _) = 0
at-splits (split i p q)   = (twice-long i + at-splits p) + (twice-long i + at-splits q)

extending-≤ : (T : Trie Bool) (p : Plan A) → extending T p ≤ at-splits p
extending-≤ T (block _ _ _ _) = tt
extending-≤ T (split i p q)   = go (at T i)
  where
  L = twice-long i
  sum : (a b d : Nat) → a ≤ b → a ≤ b + d
  sum a b d h = subst (a ≤_) (+-comm d b) (more d b a h)
  go : (d : Maybe Bool) → extendingC d T i p q ≤ (L + at-splits p) + (L + at-splits q)
  go (just false) = sum (extending T p) (L + at-splits p) (L + at-splits q) (more L (at-splits p) (extending T p) (extending-≤ T p))
  go (just true)  = more (L + at-splits p) (L + at-splits q) (extending T q) (more L (at-splits q) (extending T q) (extending-≤ T q))
  go nothing      = +-mono (written T i + extending (put i false T) p) (L + at-splits p) (written T i + extending (put i true T) q) (L + at-splits q)
    (+-mono (written T i) L (extending (put i false T) p) (at-splits p) (written-≤ T i) (extending-≤ (put i false T) p))
    (+-mono (written T i) L (extending (put i true T) q) (at-splits q) (written-≤ T i) (extending-≤ (put i true T) q))
