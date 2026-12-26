{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23N, what the symmetry means for a client that wants one answer. If the target is
-- odd and the bounds are equal, the answers come in exchanged couples and none is its own
-- partner. So no choice of one answer can respect the symmetry. Nothing here is assumed of
-- how the choice is made: it may look at the request, or at the whole list.
module CA23N.Choice where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic
open import CA23N.Query
open import CA23N.Line
open import CA23N.Right

answers-of : (t b c m : Nat) → List (Nat × Nat)
answers-of t b c m = answers (result t b c m)

------------------------------------------------------------------------
-- No fair choice

private
  odd-isn't-even : (n k : Nat) → n + n ≡ suc (k + k) → ⊥
  odd-isn't-even zero    k       ()
  odd-isn't-even (suc n) zero    e = none (trans (sym (+-suc n n)) (+-cancel 1 e))
    where
    none : {n : Nat} → suc n ≡ 0 → ⊥
    none ()
  odd-isn't-even (suc n) (suc k) e = odd-isn't-even n k (+-cancel 1 (trans (sym (+-suc n n)) (trans (+-cancel 1 e) (cong suc (+-suc k k)))))

-- No pair with an odd sum is its own partner. This is all that the example needs.
no-fixed-answer : (k b c m : Nat) (v : Nat × Nat) → v ∈ answers-of (suc (k + k)) b c m → swap v ≡ v → ⊥
no-fixed-answer k b c m v i e = odd-isn't-even (fst v) k (trans (cong (fst v +_) (sym (cong fst e))) (snd (snd (adds-up (suc (k + k)) b c m {v} i))))

-- A choice by the request. It is to follow the exchange of the bounds, and to return an answer.
no-fair-pick : (pick : (t b c : Nat) → Nat × Nat) → ((t b c : Nat) → pick t c b ≡ swap (pick t b c))
             → (k b m : Nat) → pick (suc (k + k)) b b ∈ answers-of (suc (k + k)) b b m → ⊥
no-fair-pick pick follows k b m i = no-fixed-answer k b b m _ i (sym (follows (suc (k + k)) b b))

-- A choice from the list. It is to follow the exchange of the pairs, and not to depend on
-- the direction in which the list is read. `backwards` is the one reordering that is needed.
no-fair-choice : (choose : List (Nat × Nat) → Nat × Nat) → ((vs : List (Nat × Nat)) → choose (mapped swap vs) ≡ swap (choose vs))
               → ((vs : List (Nat × Nat)) → choose (backwards vs) ≡ choose vs)
               → (k b m : Nat) → choose (answers-of (suc (k + k)) b b m) ∈ answers-of (suc (k + k)) b b m → ⊥
no-fair-choice choose follows blind k b m i = no-fixed-answer k b b m _ i
  (sym (trans (cong choose (list-exchanged (suc (k + k)) b b m)) (trans (blind (mapped swap vs)) (follows vs))))
  where
  vs = answers-of (suc (k + k)) b b m

-- With an even target and equal bounds there is an answer that is its own partner, and a
-- fair choice can return it, if the fuel suffices.
middle : (k b m : Nat) → k ≤ b → (b + b) ≤ m → ((k , k) ∈ answers-of (k + k) b b m) × (swap (k , k) ≡ (k , k))
middle k b m l e = all-there b b m k k e l l , refl

------------------------------------------------------------------------
-- The first answer

first last : {A : Set} → List A → Maybe A
first vs = nth vs 0
last  vs = first (backwards vs)

maybe : {A B : Set} → (A → B) → Maybe A → Maybe B
maybe f nothing  = nothing
maybe f (just v) = just (f v)

private
  first-mapped : (vs : List (Nat × Nat)) → first (mapped swap vs) ≡ maybe swap (first vs)
  first-mapped []       = refl
  first-mapped (v ∷ vs) = refl

  last-mapped : (vs : List (Nat × Nat)) → first (exchanged vs) ≡ maybe swap (last vs)
  last-mapped vs = trans (cong first (sym (mapped-backwards swap vs))) (first-mapped (backwards vs))

-- The first answer to the exchanged request is the partner of the LAST answer.
first-is-last : (t b c m : Nat) → first (answers-of t c b m) ≡ maybe swap (last (answers-of t b c m))
first-is-last t b c m = trans (cong first (list-exchanged t b c m)) (last-mapped (answers-of t b c m))

-- If the program draws the other number first, it is the partner of the first answer.
first-is-first : (t b c m : Nat) → first (answers (turned-result t c b m)) ≡ maybe swap (first (answers-of t b c m))
first-is-first t b c m = trans (cong (λ o → first (answers o)) (other-draw-first t b c m)) (by (result t b c m))
  where
  by : (o : Outcome (Nat × Nat)) → first (answers (with-pairs o)) ≡ maybe swap (first (answers o))
  by (outcome vs s) = first-mapped vs

------------------------------------------------------------------------
-- What an API may promise instead: the two numbers without saying which is which.

unordered : Nat × Nat → Nat × Nat
unordered (x , y) = smaller x y , (x + y) - smaller x y

private
  only-one : (m n : Nat) → m ≤ n → n ≤ m → m ≡ n
  only-one zero    zero    p q = refl
  only-one (suc m) (suc n) p q = cong suc (only-one m n p q)

  smaller-turned : (x y : Nat) → smaller x y ≡ smaller y x
  smaller-turned x y = only-one (smaller x y) (smaller y x) (one-way x y) (one-way y x)
    where
    one-way : (x y : Nat) → smaller x y ≤ smaller y x
    one-way x y = by (smaller-fits x y (smaller x y) (≤-refl (smaller x y)))
      where
      by : (smaller x y ≤ x) × (smaller x y ≤ y) → smaller x y ≤ smaller y x
      by (p , q) = smaller-greatest y x (smaller x y) q p

unordered-swap : (v : Nat × Nat) → unordered (swap v) ≡ unordered v
unordered-swap (x , y) = trans (cong (λ s → s , (y + x) - s) (smaller-turned y x)) (cong (λ n → smaller x y , n - smaller x y) (+-comm y x))

-- With equal bounds the first and the last answer are partners. So the unordered pair is
-- the same from whichever end the list is read.
same-from-both-ends : (t b m : Nat) → maybe unordered (first (answers-of t b b m)) ≡ maybe unordered (last (answers-of t b b m))
same-from-both-ends t b m = trans (cong (maybe unordered) (first-is-last t b b m)) (by (last (answers-of t b b m)))
  where
  by : (a : Maybe (Nat × Nat)) → maybe unordered (maybe swap a) ≡ maybe unordered a
  by nothing  = refl
  by (just v) = cong just (unordered-swap v)
