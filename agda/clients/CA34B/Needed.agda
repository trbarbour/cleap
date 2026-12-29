{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34B: which evidence can't be left out. The link between a source term and a tree
-- (`Translation`, one statement for each value) isn't enough: CA33A's reverse-order tree has it,
-- and there the answers about the two draws have no names at all.
module CA34B.Needed where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Types using (choiceᴺ)
open import Link.Places using (Translates)
open import Meaning.Demand using (Exp; ∅; nat; _⊗_)
open import Search.Certificate using (Translation)
open import Translated using (coinᵗ; sharedᵗ)
open import CA11H.Linked using (redrawnᵗ)
open import CA31A.Stock using (yes; no)
open import CA33A.Linked using (source-of)
open import CA33A.Order using (backwards; backwards-is-linked; at-any-supply)
open import CA33Q.Names using (Said; said; short; long)
open import CA33Q.Needed using (no-list-for-all; not-4)
open import CA34B.Agree
open import CA34B.Derived
open import CA34B.Sites

------------------------------------------------------------------------
-- 1. The reverse-order tree. It's linked to the same source term as the connector's search for a
-- run of 4, and has the same two rows. But its one question separates the two ROWS, and isn't
-- about one of the two draws.

neither : List Said
neither = said short 4 no ∷ said long 1 no ∷ []

-- With 4 short pieces and 1 long one ruled out no row is left, and the derived names say so.
none-left : (s : Supply) → search 6 (names joined s 4 4 2 neither) (tree joined s 4 4 2) ≡ outcome [] exhausted
none-left s = derived joined neither 4 4 2 6 s

-- In the reverse-order tree no list of decisions does that, whatever it's made from.
always-a-row : (δ : Decisions) → search 6 δ backwards ≡ outcome [] exhausted → ⊥
always-a-row δ = by (decided [] δ)
  where
  by : (d : Maybe Bool) → searchC d 6 δ [] (ret (0 , 1)) (ret (4 , 0)) ≡ outcome [] exhausted → ⊥
  by nothing      ()
  by (just false) ()
  by (just true)  ()

-- So nothing can be made from the source term and the link alone that is right for every tree.
Naming : Set
Naming = (t : Tree (Nat × Nat)) → Translation {nat ⊗ nat} (source-of 4 4 2) t → List Said → Decisions

link-is-not-enough : (N : Naming)
                   → ((t : Tree (Nat × Nat)) (l : Translation {nat ⊗ nat} (source-of 4 4 2) t) → search 6 (N t l neither) t ≡ outcome [] exhausted) → ⊥
link-is-not-enough N right-for-all = always-a-row (N backwards backwards-is-linked neither) (right-for-all backwards backwards-is-linked)

-- Even for the generated trees alone the source term isn't enough: the supply is missing.
source-is-not-enough : (N : Exp ∅ (nat ⊗ nat) → List Said → Decisions)
                     → ((s : Supply) → search 6 (N (source-of 4 4 2) not-4) (tree joined s 4 4 2) ≡ search 6 (names joined s 4 4 2 not-4) (tree joined s 4 4 2)) → ⊥
source-is-not-enough N h = no-list-for-all (N (source-of 4 4 2) not-4) λ s → trans (h s) (cong (λ δ → search 6 δ (tree joined s 4 4 2)) (as-by-hand not-4 4 4 2 s))

------------------------------------------------------------------------
-- 2. What the description doesn't cover, it says. A choice outside a draw, and one in another
-- recursion, aren't listed, and `Covered` is false for them.

coin-not-covered : (s : Supply) → Covered (coinᵗ s) → ⊥
coin-not-covered s ()

shared-not-covered : (s : Supply) → Covered (sharedᵗ s) → ⊥
shared-not-covered s (_ , zeros , _) = snd (zeros s)

-- CA11H's `redrawn` draws x a second time for its test. That's a draw of its own, and it's listed.
places : List Site → List Supply
places []      = []
places (σ ∷ l) = place σ ∷ places l

private
  size : {A : Set} → List A → Nat
  size []      = 0
  size (_ ∷ l) = suc (size l)

three-draws : (s : Supply) (t b c : Nat) → size (places (sites (redrawnᵗ s) (numbers t b c))) ≡ 3
three-draws s t b c = refl

------------------------------------------------------------------------
-- 3. Runs. `change` pays 4 as x + 2y: (4 , 0), (2 , 1) and (0 , 2).

private
  run-of : Program → (names-for tree-for : Supply) → List Said → Outcome (Nat × Nat)
  run-of p s s′ l = search 6 (names p s 4 4 2 l) (tree p s′ 4 4 2)

runs : (run-of change [] [] [] ≡ outcome ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) exhausted)
     × (run-of change [] [] (said long 1 no ∷ []) ≡ outcome ((4 , 0) ∷ (0 , 2) ∷ []) exhausted)
     × (run-of change (right []) (right []) (said long 1 no ∷ []) ≡ outcome ((4 , 0) ∷ (0 , 2) ∷ []) exhausted)
     × (run-of joined [] [] (said long 1 no ∷ []) ≡ outcome ((4 , 0) ∷ []) exhausted)
runs = refl , refl , refl , refl

-- Names for another supply: nobody asks for them, or not for what was meant.
elsewhere : run-of change [] (left []) (said long 1 no ∷ []) ≡ outcome ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) exhausted
elsewhere = refl
