{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23I, closed runs of `Kics.Runtime.search` with numbers written by hand, and wrong ways
-- to count. Three common bits: which alternative, x, and z. The caller sees x and z. The
-- private bit is y, and w is a second one.
module CA23I.Controls where

open import Kics.Base
open import Kics.Runtime using (answers ; status ; exhausted ; cut)
open import CA13H.Brute using (flip)
open import CA13H.Language using (Val ; Var ; Problem ; _is_)
open import CA15B.Program using (Partial ; leaf ; dead ; read)
open import CA15B.Link using (Keys ; Distinct)
open import CA15C.Finite using (size)
open import CA18C.Spec using (Shown)
open import CA18H.Lists using (total)
open import CA19D.Spec using (Branch ; branch ; filtered)
open import CA20E.Count using () renaming (completions to completions-of)
open import CA21I.Count using (Clause ; _is_or_is_ ; by-common ; by-own ; more ; common-is ; if-common)
open import CA23I.Cases
open import CA23I.Exact

key : Keys 3
key (inl _)             = []
key (inr (inl _))       = false ∷ []
key (inr (inr (inl _))) = false ∷ false ∷ []

key-distinct : Distinct 3 key
key-distinct (inl _)             (inl _)             _ = refl
key-distinct (inr (inl _))       (inr (inl _))       _ = refl
key-distinct (inr (inr (inl _))) (inr (inr (inl _))) _ = refl
key-distinct (inl _)             (inr (inl _))       ()
key-distinct (inl _)             (inr (inr (inl _))) ()
key-distinct (inr (inl _))       (inl _)             ()
key-distinct (inr (inl _))       (inr (inr (inl _))) ()
key-distinct (inr (inr (inl _))) (inl _)             ()
key-distinct (inr (inr (inl _))) (inr (inl _))       ()

-- What the caller sees, the newest first: z and then x. The common bits are below them.
shows-xz : Shown 3 2
shows-xz = (tt , (false , just (inr (inl tt)))) , (false , just (inr (inr (inl tt))))

x z : Var 5
x = inr (inl tt)
z = inl tt

xz-are : Bool → Bool → Problem 2
xz-are a b = inr (inl tt) is a ∷ inl tt is b ∷ []

leaf-of : Mixed 5 → Search* 3 2
leaf-of l = leaf (shows-xz , l)

-- One alternative, and two
chosen : Mixed 5 → Search* 3 2
chosen l = read (inl tt) (leaf-of l) dead

two* : Mixed 5 → Mixed 5 → Search* 3 2
two* l₁ l₂ = read (inl tt) (leaf-of l₁) (leaf-of l₂)

at-fuel : Nat → Problem 2 → Search* 3 2 → Nat
at-fuel f cs t = counted-now 3 2 key f cs t

listed : Nat → Problem 2 → Search* 3 2 → Nat
listed f cs t = size (filtered 3 2 cs (expanded* 3 2 f t))

-- The numbers for x, z = 00, 01, 10, 11, and all together
table : Mixed 5 → (Nat × Nat × Nat × Nat) × Nat
table l = (now (xz-are false false) , now (xz-are false true) , now (xz-are true false) , now (xz-are true true)) , now []
  where
  now : Problem 2 → Nat
  now cs = at-fuel 1 cs (chosen l)

------------------------------------------------------------------------
-- 1. `(x or y) and (z or not y)`

x-or-y z-or-not-y z-or-y x-or-not-y not-x-or-y not-x-or-not-y : Clause 1 5
x-or-y         = x is true or inl tt is true
z-or-not-y     = z is true or inl tt is false
z-or-y         = z is true or inl tt is true
x-or-not-y     = x is true or inl tt is false
not-x-or-y     = x is false or inl tt is true
not-x-or-not-y = x is false or inl tt is false

one-bit : List (Clause 1 5) → Mixed 5
one-bit cs = mixed (branch 1 []) cs

shared : Mixed 5
shared = one-bit (x-or-y ∷ z-or-not-y ∷ [])

shared-table : table shared ≡ ((0 , 1 , 1 , 2) , 4)
shared-table = refl

-- The specification, listed: the same numbers
shared-listed : (listed 1 [] (chosen shared) ≡ 4) × (listed 1 (xz-are false false) (chosen shared) ≡ 0) × (listed 1 (xz-are true true) (chosen shared) ≡ 2)
shared-listed = refl , refl , refl

-- With x and z false each clause alone has a private solution. Together they have none.
each-alone : (at-fuel 1 (xz-are false false) (chosen (one-bit (x-or-y ∷ []))) ≡ 1) × (at-fuel 1 (xz-are false false) (chosen (one-bit (z-or-not-y ∷ []))) ≡ 1)
           × (at-fuel 1 (xz-are false false) (chosen shared) ≡ 0)
each-alone = refl , refl , refl

-- The order of the clauses doesn't matter.
other-order : table (one-bit (z-or-not-y ∷ x-or-y ∷ [])) ≡ table shared
other-order = refl

------------------------------------------------------------------------
-- 2. The same literal in both clauses, a clause twice, and opposite common literals

same-literal : table (one-bit (x-or-y ∷ z-or-y ∷ [])) ≡ ((1 , 1 , 1 , 2) , 5)
same-literal = refl

clause-twice : table (one-bit (x-or-y ∷ x-or-y ∷ [])) ≡ table (one-bit (x-or-y ∷ []))
clause-twice = refl

-- x decides which clause asks for y. The first pair asks for `y is not x`, the second for y.
opposite : (table (one-bit (x-or-y ∷ not-x-or-not-y ∷ [])) ≡ ((1 , 1 , 1 , 1) , 4)) × (table (one-bit (x-or-y ∷ not-x-or-y ∷ [])) ≡ ((1 , 1 , 1 , 1) , 4))
opposite = refl , refl

-- `(x or y) and (x or not y)` is x.
same-common : table (one-bit (x-or-y ∷ x-or-not-y ∷ [])) ≡ ((0 , 0 , 2 , 2) , 4)
same-common = refl

------------------------------------------------------------------------
-- 3. y is fixed before

fixed : Bool → Mixed 5
fixed b = mixed (branch 1 (inl tt is b ∷ [])) (x-or-y ∷ z-or-not-y ∷ [])

fixed-tables : (table (fixed true) ≡ ((0 , 1 , 0 , 1) , 2)) × (table (fixed false) ≡ ((0 , 0 , 1 , 1) , 2))
fixed-tables = refl , refl

------------------------------------------------------------------------
-- 4. Different private bits: here the numbers of the clauses do multiply.

apart-bits : Mixed 5
apart-bits = mixed (branch 2 []) ((x is true or inl tt is true) ∷ (z is true or inr (inl tt) is true) ∷ [])

apart-table : table apart-bits ≡ ((1 , 2 , 2 , 4) , 9)
apart-table = refl

------------------------------------------------------------------------
-- 5. Three clauses take eight cases.

three : List (Clause 1 5)
three = x-or-y ∷ z-or-not-y ∷ x-or-not-y ∷ []

three-clauses : (size (cases (branch 1 []) three) ≡ 8) × (table (one-bit three) ≡ ((0 , 0 , 1 , 2) , 3))
three-clauses = refl , refl

------------------------------------------------------------------------
-- 6. Two tags, and a cut. The left alternative reads x first.

numbers : Nat → Problem 2 → Search* 3 2 → List Nat
numbers f cs t = go (by-tag* 3 2 cs (answers (runtime* 3 2 key f t)))
  where
  go : List (Partial 3 × Nat) → List Nat
  go []             = []
  go ((_ , n) ∷ ns) = n ∷ go ns

two-tags : (numbers 1 [] (two* shared (one-bit [])) ≡ 4 ∷ 8 ∷ []) × (numbers 1 (xz-are false false) (two* shared (one-bit [])) ≡ 0 ∷ 2 ∷ [])
two-tags = refl , refl

cut-left : Search* 3 2
cut-left = read (inl tt) (read (inr (inl tt)) (leaf-of shared) (leaf-of shared)) (leaf-of (one-bit []))

by-fuel : (numbers 0 [] cut-left ≡ []) × (numbers 1 [] cut-left ≡ 8 ∷ []) × (numbers 2 [] cut-left ≡ 1 ∷ 3 ∷ 8 ∷ []) × (at-fuel 9 [] cut-left ≡ 12)
        × (listed 1 [] cut-left ≡ 8) × (listed 2 [] cut-left ≡ 12)
by-fuel = refl , refl , refl , refl , refl , refl

by-status : (status (runtime* 3 2 key 1 cut-left) ≡ cut) × (status (runtime* 3 2 key 2 cut-left) ≡ exhausted)
by-status = refl , refl

------------------------------------------------------------------------
-- 7. Wrong: four cases, too, but where neither common literal holds only the first clause's
-- private literal is asked for, as if the second one had a bit of its own.

not-common : (b : Branch 5) → Clause (Branch.locals b) 5 → Branch 5
not-common b c = more b (common-is c (flip (if-common c)) ∷ [])

separate : Clause 1 5 → Clause 1 5 → List (Branch 5)
separate c d = by-common (by-common b c) d ∷ by-own (by-common b c) d ∷ by-common (by-own b c) d ∷ not-common (by-own b c) d ∷ []
  where b = branch 1 []

separately : Clause 1 5 → Clause 1 5 → Problem 2 → Nat
separately c d cs = total (λ z → total (λ b → completions-of 3 2 cs (as-case z b)) (separate c d)) (answers (runtime* 3 2 key 1 (chosen (one-bit (c ∷ d ∷ [])))))

Separate-counts : Set
Separate-counts = (c d : Clause 1 5) (cs : Problem 2) → separately c d cs ≡ at-fuel 1 cs (chosen (one-bit (c ∷ d ∷ [])))
not-separate : Separate-counts → ⊥
not-separate h with h x-or-y z-or-not-y (xz-are false false)
... | ()

-- It is right where a common literal holds, and where both clauses ask for the same literal.
unnoticed : (separately x-or-y z-or-not-y (xz-are true false) ≡ 1) × (separately x-or-y z-or-y (xz-are false false) ≡ 1)
unnoticed = refl , refl
