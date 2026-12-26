{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22J, closed cases with results written by hand, and wrong ways to go on from a pair.
module CA22J.Controls where

open import Agda.Builtin.Nat using (_<_)
open import Kics.Base
open import Kics.Bag using (cong)
open import Kics.Runtime
open import CA20L.Priced
open import CA20L.Product using (Separate ; pair)
open import CA13A.Stream using (yield ; done ; take ; taken)
open import CA22J.Continue
open import CA22J.Flow
open import CA22J.Threaded
open import CA22J.Sums

a b c d : ID
a = false ∷ []
b = true ∷ []
c = true ∷ true ∷ []
d = false ∷ true ∷ []

-- The first number costs 1. The second one costs 1 or 2, and a failed way costs 2.
one-of-two one-of-three : Tree Nat
one-of-two   = choice a (ret 0) (ret 1)
one-of-three = choice b (ret 5) (choice c (ret 6) fail)

apart : Separate one-of-two one-of-three
apart i (inl refl) (inl ())
apart i (inl refl) (inr (inl ()))
apart i (inl refl) (inr (inr (inl ())))
apart i (inl refl) (inr (inr (inr (inl ()))))
apart i (inl refl) (inr (inr (inr (inr ()))))
apart i (inr (inl ()))
apart i (inr (inr ()))

Then : Set
Then = Nat × Nat → Tree Nat

whole : Then → Nat → Outcome Nat
whole k n = search n [] (pair one-of-two one-of-three >>=ᵀ k)

by-product : Then → Nat → Outcome Nat
by-product k n = continued (searching k) n [] one-of-two one-of-three

------------------------------------------------------------------------
-- 1. Continuations

-- It fails for the second number 5.
picky : Then
picky (x , 5) = fail
picky (x , y) = ret (x + y)
failing : (by-product picky 3 ≡ outcome (6 ∷ 7 ∷ []) exhausted) × (by-product picky 2 ≡ outcome [] cut) × (by-product picky 3 ≡ whole picky 3)
failing = refl , refl , refl

-- It reads a key of the first tree and one of the second. Each pair gets one answer.
rereads : Then
rereads _ = choice a (choice b (ret 1) (ret 2)) (choice b (ret 3) (ret 4))
repeated-keys : (by-product rereads 3 ≡ outcome (1 ∷ 2 ∷ 3 ∷ 4 ∷ []) exhausted) × (by-product rereads 3 ≡ whole rereads 3)
repeated-keys = refl , refl

-- One more choice. With 3 units the pairs with 5 can pay for it and those with 6 can't.
one-more : Then
one-more (x , y) = choice d (ret y) (ret (10 + y))
unequal-left : (by-product one-more 3 ≡ outcome (5 ∷ 15 ∷ 5 ∷ 15 ∷ []) cut) × (by-product one-more 3 ≡ whole one-more 3)
unequal-left = refl , refl
all-paid : by-product one-more 4 ≡ outcome (5 ∷ 15 ∷ 6 ∷ 16 ∷ 5 ∷ 15 ∷ 6 ∷ 16 ∷ []) exhausted
all-paid = refl

-- The cut comes from a way that has no answer: in the second tree, or in the continuation.
only-five : Then
only-five (x , 5) = ret 5
only-five (x , y) = choice d fail fail
cut-by-failures : (by-product only-five 2 ≡ outcome (5 ∷ 5 ∷ []) cut) × (by-product only-five 3 ≡ outcome (5 ∷ 5 ∷ []) cut) × (by-product only-five 4 ≡ outcome (5 ∷ 5 ∷ []) exhausted)
cut-by-failures = refl , refl , refl

------------------------------------------------------------------------
-- 2. The generated query with bound 1. The sum, and a number below it: 2 and 1, 2 and 0, 1 and 0
-- in two ways. The two zeros fail.

generated : (sums-product 1 3 [] ≡ outcome ((2 , 1) ∷ (2 , 0) ∷ (1 , 0) ∷ (1 , 0) ∷ []) exhausted) × (sums-product 1 2 [] ≡ outcome ((1 , 0) ∷ (1 , 0) ∷ []) cut)
generated = refl , refl
as-searched : (sums-product 1 2 [] ≡ search 2 [] (sums-tree 1)) × (sums-product 2 5 [] ≡ search 5 [] (sums-tree 2))
as-searched = refl , refl

------------------------------------------------------------------------
-- 3. Wrong ways. `fuel` gets the limit of the whole search and what is left. `past` gets the
-- decisions of the second tree's way, of the first one's, and the caller's.

threading : (Nat → Nat → Nat) → (Decisions → Decisions → Decisions → Decisions) → {A B C : Set} → Client A B C → Nat → Decisions → Tree A → Tree B → Outcome C
threading fuel past go n δ t u = walk (λ m own a → serve (λ left x → go (fuel n left) (past (fst x) own δ) a (snd x)) m (capped (m < priciest n 0 δ u)) (offers with-way n 0 [] δ u)) n [] δ t

what-is-left whole-limit : Nat → Nat → Nat
what-is-left n left = left
whole-limit  n left = n

all-of no-second no-first no-caller : Decisions → Decisions → Decisions → Decisions
all-of    own₂ own₁ δ = own₂ ++ (own₁ ++ δ)
no-second own₂ own₁ δ = own₁ ++ δ
no-first  own₂ own₁ δ = own₂ ++ δ
no-caller own₂ own₁ δ = own₂ ++ own₁

-- The right choice of both is the product itself.
right-way : {A B C : Set} (go : Client A B C) (n : Nat) (δ : Decisions) (t : Tree A) (u : Tree B) → threading what-is-left all-of go n δ t u ≡ continued go n δ t u
right-way go n δ t u = refl

Works : (Nat → Nat → Nat) → (Decisions → Decisions → Decisions → Decisions) → Set
Works fuel past = (k : Then) (n : Nat) (δ : Decisions) → threading fuel past (searching k) n δ one-of-two one-of-three ≡ search n δ (pair one-of-two one-of-three >>=ᵀ k)

size : {A : Set} → List A → Nat
size []       = 0
size (_ ∷ xs) = suc (size xs)

-- Every continuation starts with the original budget: with 3 units it finds 8 answers and not 4.
original-budget : Works whole-limit all-of → ⊥
original-budget w with cong (λ o → size (answers o)) (w one-more 3 [])
... | ()
first-forgotten : Works what-is-left no-first → ⊥
first-forgotten w with cong (λ o → size (answers o)) (w rereads 9 [])
... | ()
second-forgotten : Works what-is-left no-second → ⊥
second-forgotten w with cong (λ o → size (answers o)) (w rereads 9 [])
... | ()
caller-forgotten : Works what-is-left no-caller → ⊥
caller-forgotten w with cong (λ o → size (answers o)) (w one-more 9 ((d , true) ∷ []))
... | ()

------------------------------------------------------------------------
-- 4. What may be dropped. `one-more` reads the key `d` only, so the pair's own decisions needn't
-- reach it. For `rereads` they have to.

dropped : (continued (narrowed (d ∷ []) (searching one-more)) 4 [] one-of-two one-of-three ≡ whole one-more 4)
        × (only (d ∷ []) ((a , true) ∷ (d , true) ∷ (b , false) ∷ []) ≡ (d , true) ∷ [])
dropped = refl , refl

------------------------------------------------------------------------
-- 5. A tree on the right that shares a key with the left one isn't covered.

shares : Tree Nat
shares = choice a (ret 5) (ret 6)
needs-separate : ((t u : Tree Nat) → continued (searching λ v → ret v) 9 [] t u ≡ search 9 [] (pair t u >>=ᵀ λ v → ret v)) → ⊥
needs-separate w with cong (λ o → size (answers o)) (w one-of-two shares)
... | ()

------------------------------------------------------------------------
-- 6. The first answer of the stream doesn't need the rest of the second tree. This one has 2^100
-- ways, and the greatest price would take them all.

huge : Nat → ID → Tree Nat
huge zero    i = ret 0
huge (suc n) i = choice i (huge n (true ∷ i)) (huge n (true ∷ i))

early : take 1 (flowing (λ v → ret v) 200 [] one-of-two (huge 100 b)) ≡ taken ((0 , 0) ∷ []) nothing
early = refl
streamed : flowing one-more 3 [] one-of-two one-of-three ≡ yield 5 (yield 15 (yield 5 (yield 15 (done cut))))
streamed = refl
-- `tossed` with bound 1: each sum with 0 and 1
with-coin : (tossed-product 1 2 [] ≡ outcome [] cut) × (tossed-product 1 3 [] ≡ outcome ((2 , 0) ∷ (2 , 1) ∷ (1 , 0) ∷ (1 , 1) ∷ (1 , 0) ∷ (1 , 1) ∷ (0 , 0) ∷ (0 , 1) ∷ []) exhausted)
with-coin = refl , refl
