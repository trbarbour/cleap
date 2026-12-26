{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21I, closed runs of `Kics.Runtime.search` with numbers written by hand, and wrong
-- ways to count. The two common bits are CA20E's: which alternative, and x, which the caller
-- sees. An alternative's private bit is y, and z is a second one.
module CA21I.Controls where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime using (answers ; status ; exhausted ; cut)
open import CA13H.Language using (Val ; Var ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA15B.Program using (leaf ; dead ; read ; Partial)
open import CA15C.Finite using (size)
open import CA15D.Rows using (map)
open import CA18H.Lists using (_*_ ; total)
open import CA19D.Spec using (Branch ; branch ; completions ; skip ; filtered)
open import CA19D.Controls using (shows-x ; x-is ; free₀ ; ⟪_,_⟫ ; — ; F ; T)
open import CA20E.Count using (rows-left ; without-locals) renaming (completions to completions-of)
open import CA20E.Controls using (key ; key-distinct)
open import CA21I.Count
open import CA21I.Exact

x : Var 3
x = inl tt

x-or-y : Clause 1 3
x-or-y = x is true or inl tt is true

plain : Branch 3 → Loose 3
plain b = loose b nothing

two⁺ : Loose 3 → Loose 3 → Search⁺ 2 1
two⁺ l₁ l₂ = read (inl tt) (leaf (shows-x , l₁)) (leaf (shows-x , l₂))

alone : Loose 3 → Search⁺ 2 1
alone l = leaf (shows-x , l)

at-fuel : Nat → Problem 1 → Search⁺ 2 1 → Nat
at-fuel f cs t = counted-now 2 1 key f cs t

tags : Nat → Problem 1 → Search⁺ 2 1 → List (Partial 2 × Nat)
tags f cs t = by-tag⁺ 2 1 cs (answers (runtime⁺ 2 1 key f t))

-- `alone` reads no common bit. So the alternative bit is open too, and doubles each number.
-- `chosen` has read it, and has the numbers of one alternative.
chosen : Loose 3 → Search⁺ 2 1
chosen l = read (inl tt) (leaf (shows-x , l)) dead

------------------------------------------------------------------------
-- 1. `x or y`: one completion if x is false, two if it is true

y-private : Loose 3
y-private = loose (branch 1 []) (just x-or-y)

or-counted : (at-fuel 1 [] (chosen y-private) ≡ 3) × (at-fuel 1 (x-is false) (chosen y-private) ≡ 1) × (at-fuel 1 (x-is true) (chosen y-private) ≡ 2)
           × (at-fuel 0 [] (alone y-private) ≡ 6)
or-counted = refl , refl , refl , refl

-- The specification, listed: the same numbers
listed : Nat → Problem 1 → Search⁺ 2 1 → Nat
listed f cs t = size (filtered 2 1 cs (expanded⁺ 2 1 f t))

or-listed : (listed 1 [] (chosen y-private) ≡ 3) × (listed 1 (x-is false) (chosen y-private) ≡ 1) × (listed 1 (x-is true) (chosen y-private) ≡ 2)
or-listed = refl , refl , refl

-- Three different numbers for one answer: paths, visible rows, and extensions (which are counted)
paths-now visible-now : Problem 1 → Loose 3 → Nat
paths-now   cs l = size (answers (runtime⁺ 2 1 key 1 (chosen l)))
visible-now cs l = total (λ z → rows-left (without-locals 2 1 cs (without-clause z))) (answers (runtime⁺ 2 1 key 1 (chosen l)))

three-numbers : (paths-now [] y-private ≡ 1) × (visible-now [] y-private ≡ 2) × (at-fuel 1 [] (chosen y-private) ≡ 3)
three-numbers = refl , refl , refl

-- Without the clause there are four, and it takes one away: both false.
or-before : (before-clauses 2 1 key key-distinct 1 [] (chosen y-private) ≡ 4) × (all-missed 2 1 key key-distinct 1 [] (chosen y-private) ≡ 1)
or-before = refl , refl

-- Beside an alternative without private bits and without a clause; and with a second private bit
beside-plain : (tags 1 [] (two⁺ y-private (plain free₀)) ≡ (⟪ F , — ⟫ , 3) ∷ (⟪ T , — ⟫ , 2) ∷ [])
             × (tags 1 (x-is false) (two⁺ y-private (plain free₀)) ≡ (⟪ F , — ⟫ , 1) ∷ (⟪ T , — ⟫ , 1) ∷ [])
             × (at-fuel 1 [] (chosen (loose (branch 2 []) (just (x is true or inl tt is true)))) ≡ 6)
beside-plain = refl , refl , refl

-- The other signs: `not x or not y`
both-negated : (at-fuel 1 (x-is false) (chosen (loose (branch 1 []) (just (x is false or inl tt is false)))) ≡ 2)
             × (at-fuel 1 (x-is true)  (chosen (loose (branch 1 []) (just (x is false or inl tt is false)))) ≡ 1)
both-negated = refl , refl

------------------------------------------------------------------------
-- 2. What is known of y before

y : Var (1 + 3)
y = inl tt

forced-true forced-false equal different : Loose 3
forced-true  = loose (branch 1 (y is true ∷ []))        (just x-or-y)
forced-false = loose (branch 1 (y is false ∷ []))       (just x-or-y)
equal        = loose (branch 1 ((y ≐ skip 1 x) ∷ []))   (just x-or-y)
different    = loose (branch 1 ((y ≢ skip 1 x) ∷ []))   (just x-or-y)

both-ways : Loose 3 → Nat × Nat
both-ways l = at-fuel 1 (x-is false) (chosen l) , at-fuel 1 (x-is true) (chosen l)

known-before : (both-ways forced-true ≡ (1 , 1)) × (both-ways forced-false ≡ (0 , 1)) × (both-ways equal ≡ (0 , 1)) × (both-ways different ≡ (1 , 1))
known-before = refl , refl , refl , refl

missed-of : Loose 3 → Nat
missed-of l = all-missed 2 1 key key-distinct 1 [] (chosen l)

-- Where the clause says nothing new, CA20E's number is back, by `vacuous`.
which-are-vacuous : (missed-of forced-true ≡ 0) × (missed-of different ≡ 0) × (missed-of forced-false ≡ 1) × (missed-of equal ≡ 1)
which-are-vacuous = refl , refl , refl , refl

old-number : counted-now 2 1 key 1 [] (chosen different) ≡ before-clauses 2 1 key key-distinct 1 [] (chosen different)
old-number = vacuous 2 1 key key-distinct 1 [] (chosen different) refl

------------------------------------------------------------------------
-- 3. x is decided on the path. Then each path has one of the two numbers.

x-read : Search⁺ 2 1
x-read = read (inr (inl tt)) (leaf (shows-x , y-private)) (leaf (shows-x , y-private))

decided-on-path : tags 1 [] x-read ≡ (⟪ — , F ⟫ , 2) ∷ (⟪ — , T ⟫ , 4) ∷ []
decided-on-path = refl

------------------------------------------------------------------------
-- 4. An inconsistent alternative: by its conditions, or only by the clause. The tag stays.

contrary : Loose 3
contrary = loose (branch 1 (y is true ∷ y is false ∷ [])) (just x-or-y)

by-the-clause : Loose 3
by-the-clause = loose (branch 1 (y is false ∷ skip 1 x is false ∷ [])) (just x-or-y)

inconsistent : (tags 1 [] (two⁺ contrary y-private) ≡ (⟪ F , — ⟫ , 0) ∷ (⟪ T , — ⟫ , 3) ∷ [])
             × (tags 1 [] (two⁺ by-the-clause y-private) ≡ (⟪ F , — ⟫ , 0) ∷ (⟪ T , — ⟫ , 3) ∷ [])
inconsistent = refl , refl

------------------------------------------------------------------------
-- 5. A cut. The left alternative reads x first.

cut-left : Search⁺ 2 1
cut-left = read (inl tt) x-read (leaf (shows-x , plain free₀))

by-fuel : (at-fuel 0 [] cut-left ≡ 0) × (at-fuel 1 [] cut-left ≡ 2) × (at-fuel 2 [] cut-left ≡ 5) × (at-fuel 9 [] cut-left ≡ 5)
by-fuel = refl , refl , refl , refl

by-status : (status (runtime⁺ 2 1 key 1 cut-left) ≡ cut) × (status (runtime⁺ 2 1 key 2 cut-left) ≡ exhausted)
by-status = refl , refl

------------------------------------------------------------------------
-- 6. Wrong ways to count

-- One multiplier for the visible rows of this alternative
Uniform : Set
Uniform = Σ Nat λ g → (cs : Problem 1) → at-fuel 1 cs (chosen y-private) ≡ visible-now cs y-private * g
not-uniform : Uniform → ⊥
not-uniform (g , h) = apart (trans (h (x-is false)) (sym (h (x-is true))))
  where
  apart : 1 ≡ 2 → ⊥
  apart ()

-- The two literals counted one after the other, without `x is false` in the second case. The
-- completion with both of them is there twice.
overlapping : Problem 1 → Nat
overlapping cs = total (λ z → completions-of 2 1 cs (with-branch z (by-common b x-or-y)) + completions-of 2 1 cs (with-branch z (more b (own-is x-or-y true ∷ []))))
                       (answers (runtime⁺ 2 1 key 1 (chosen y-private)))
  where b = branch 1 []

twice-counted : (overlapping [] ≡ 4) × (overlapping (x-is true) ≡ 3) × (overlapping (x-is false) ≡ 1)
twice-counted = refl , refl , refl

Overlap-counts : Set
Overlap-counts = (cs : Problem 1) → overlapping cs ≡ at-fuel 1 cs (chosen y-private)
not-overlap : Overlap-counts → ⊥
not-overlap h with h []
... | ()

-- With x false alone nobody would notice.
unnoticed : overlapping (x-is false) ≡ at-fuel 1 (x-is false) (chosen y-private)
unnoticed = refl
