{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11C, counts of the definitions, for the list, CA10D's trie and compressed
-- paths side by side. Comparing, splitting and copying are counted apart. They are
-- counts of what the definitions do. What a compiled program does is measured.
module CA11C.Count where

open import Kics.Base
open import Kics.Runtime
open import Search.Programs using (up-to; tree)
import CA10D.Trie as Plain
open import CA10D.Workloads using (length; scan; visits)
open import CA11C.Compressed
open import CA11C.Deep using (calls-tree; pairs-tree)

-- Calls of `meet`, the last one of each label included.
meets : ID → ID → Nat
meets (false ∷ w) (false ∷ i) = suc (meets w i)
meets (true ∷ w)  (true ∷ i)  = suc (meets w i)
meets _           _           = 1

record Work : Set where
  constructor work
  field
    compared splits prefix made : Nat     -- calls of `meet`; splits of a label; bits copied for them; nodes made

_⊕_ : Work → Work → Work
work a b c d ⊕ work a′ b′ c′ d′ = work (a + a′) (b + b′) (c + c′) (d + d′)

looking  : {V : Set} → Trie V → ID → Nat
lookingM : {V : Set} → Meet → Trie V → Trie V → Nat
looking leaf           i = 0
looking (node w _ l r) i = meets w i + lookingM (meet w i) l r
lookingM (beyond false i) l r = looking l i
lookingM (beyond true i)  l r = looking r i
lookingM _                l r = 0

putting  : {V : Set} → ID → Trie V → Work
puttingM : {V : Set} → Meet → ID → ID → Trie V → Trie V → Work
putting i leaf           = work 0 0 0 1
putting i (node w _ l r) = work (meets w i) 0 0 0 ⊕ puttingM (meet w i) w i l r
puttingM same             w i l r = work 0 0 0 1
puttingM (beyond false j) w i l r = work 0 0 0 1 ⊕ putting j l
puttingM (beyond true j)  w i l r = work 0 0 0 1 ⊕ putting j r
puttingM (inside _ _)     w i l r = work 0 1 0 2
puttingM (apart _ _ _)    w i l r = work 0 1 (length (common w i)) 3

-- The compiled program puts a decision in only when a later choice looks something up,
-- so an update is counted on a side that has a choice next.
asks : {A : Set} → Tree A → Bool
asks (choice _ _ _) = true
asks _              = false

when : Bool → Work → Work
when true  a = a
when false a = work 0 0 0 0

record Costs : Set where
  constructor costs
  field
    lookups   : Nat
    list      : Nat       -- calls of `sameID`
    visited   : Nat       -- nodes and leaves of the plain trie
    copied    : Nat       -- nodes that the plain trie's `put` makes
    look      : Nat       -- calls of `meet` in lookups
    updates   : Work

_⊞_ : Costs → Costs → Costs
costs a b c d e f ⊞ costs a′ b′ c′ d′ e′ f′ = costs (a + a′) (b + b′) (c + c′) (d + d′) (e + e′) (f ⊕ f′)

none : Costs
none = costs 0 0 0 0 0 (work 0 0 0 0)

update : Bool → ID → Trie Bool → Costs
update false i t = none
update true  i t = costs 0 0 0 (suc (length i)) 0 (putting i t)

count  : {A : Set} → Nat → Decisions → Plain.Trie Bool → Trie Bool → Tree A → Costs
countC : {A : Set} → Maybe Bool → Nat → Decisions → Plain.Trie Bool → Trie Bool → ID → Tree A → Tree A → Costs
count n δ p t (ret _)        = none
count n δ p t fail           = none
count n δ p t (choice i l r) = costs 1 (snd (scan i δ)) (visits p i) 0 (looking t i) (work 0 0 0 0) ⊞ countC (decided i δ) n δ p t i l r
countC (just false) n       δ p t i l r = count n δ p t l
countC (just true)  n       δ p t i l r = count n δ p t r
countC nothing      zero    δ p t i l r = none
countC nothing      (suc n) δ p t i l r =
  (update (asks l) i t ⊞ count n ((i , false) ∷ δ) (Plain.put i false p) (put i false t) l)
    ⊞ (update (asks r) i t ⊞ count n ((i , true) ∷ δ) (Plain.put i true p) (put i true t) r)

counted : {A : Set} → Nat → Tree A → Costs
counted n = count n [] Plain.leaf leaf

-- Three choices after two calls. The words have 7, 9 and 11 bits, each the beginning of
-- the next, so there is no split.
_ : counted 3 (calls-tree 3 2) ≡ costs 3 26 21 18 18 (work 8 0 0 3)
_ = refl
