{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35E, the part that runs. A short reason why a block shows no tuple. A condition of a block
-- says that a name has a given bit, that two names are equal, or that they differ. With one point for
-- the constant 0 each condition is an edge between two points, and says whether their bits are the same.
-- A closed walk that meets "not the same" an odd number of times can't be satisfied. The certificate is
-- the list of the places of its conditions, and the checker walks along it. The finder is CA13H's store,
-- which also remembers for each defined name the walk that its definition comes from. There is no proof here.
module CA35E.Cycle where

open import Kics.Base
open import CA13H.Language using (Var ; Val ; Atom ; Problem)
open import CA13H.Store using (Form ; Store ; start ; xor ; negated ; top ; lower ; sides ; model)
open import CA15C.Finite using (size)
open import CA21J.Tuples using (Selection ; picked)
open import CA27F.Union using (Block ; block ; joint)

------------------------------------------------------------------------
-- 1. Conditions as edges

-- `nothing` is the constant 0.
Point : Nat → Set
Point w = Maybe (Var w)

from to : {w : Nat} → Atom w → Point w
from c = snd (fst (sides c))
to   c = snd (snd (sides c))

-- Do the two ends have different bits?
differ : {w : Nat} → Atom w → Bool
differ c = xor (fst (fst (sides c))) (fst (snd (sides c)))

same-var : (w : Nat) → Var w → Var w → Bool
same-var (suc w) (inl _) (inl _) = true
same-var (suc w) (inl _) (inr _) = false
same-var (suc w) (inr _) (inl _) = false
same-var (suc w) (inr x) (inr y) = same-var w x y

same-point : (w : Nat) → Point w → Point w → Bool
same-point w nothing  nothing  = true
same-point w nothing  (just _) = false
same-point w (just _) nothing  = false
same-point w (just x) (just y) = same-var w x y

at : {A : Set} → List A → Nat → Maybe A
at []       n       = nothing
at (c ∷ cs) zero    = just c
at (c ∷ cs) (suc n) = at cs n

------------------------------------------------------------------------
-- 2. The checker

Certificate : Set
Certificate = List Nat

-- Along one condition, from a point that must be one of its ends
along : {w : Nat} → Point w → Atom w → Maybe (Point w × Bool)
along {w} u c = by (same-point w u (from c)) (same-point w u (to c))
  where
  by : Bool → Bool → Maybe (Point w × Bool)
  by true  _     = just (to c , differ c)
  by false true  = just (from c , differ c)
  by false false = nothing

step : {w : Nat} → Point w → Maybe (Atom w) → Maybe (Point w × Bool)
step u nothing  = nothing
step u (just c) = along u c

-- The last point, and whether its bit differs from the first one's. The Boolean says it so far.
walk      : {w : Nat} → Problem w → Point w → Bool → Certificate → Maybe (Point w × Bool)
walk-from : {w : Nat} → Problem w → Bool → Maybe (Point w × Bool) → Certificate → Maybe (Point w × Bool)
walk ds u p []       = just (u , p)
walk ds u p (n ∷ ns) = walk-from ds p (step u (at ds n)) ns
walk-from ds p nothing        ns = nothing
walk-from ds p (just (v , q)) ns = walk ds v (xor p q) ns

back-with-other-bit : {w : Nat} → Point w → Maybe (Point w × Bool) → Bool
back-with-other-bit u nothing            = false
back-with-other-bit u (just (v , false)) = false
back-with-other-bit u (just (v , true))  = same-point _ v u

closes : {w : Nat} → Problem w → Certificate → Point w → Bool
closes ds ns u = back-with-other-bit u (walk ds u false ns)

-- The walk begins at one of the two ends of its first condition.
check : {w : Nat} → Problem w → Certificate → Bool
check ds []       = false
check ds (n ∷ ns) = by (at ds n)
  where
  by : Maybe (Atom _) → Bool
  by nothing  = false
  by (just c) = closes ds (n ∷ ns) (from c) || closes ds (n ∷ ns) (to c)

------------------------------------------------------------------------
-- 3. Walks without a condition taken there and straight back

onto : List Nat → List Nat → List Nat
onto []       ys = ys
onto (x ∷ xs) ys = onto xs (x ∷ ys)

back : List Nat → List Nat
back xs = onto xs []

same-nat : Nat → Nat → Bool
same-nat = _==_
  where open import Agda.Builtin.Nat using (_==_)

-- The first walk is given backwards.
seam      : List Nat → List Nat → List Nat
seam-when : Bool → Nat → List Nat → Nat → List Nat → List Nat
seam []       ys       = ys
seam (x ∷ xs) []       = onto (x ∷ xs) []
seam (x ∷ xs) (y ∷ ys) = seam-when (same-nat x y) x xs y ys
seam-when true  x xs y ys = seam xs ys
seam-when false x xs y ys = onto (x ∷ xs) (y ∷ ys)

infixr 5 _then_
_then_ : List Nat → List Nat → List Nat
xs then ys = seam (back xs) ys

------------------------------------------------------------------------
-- 4. The finder: CA13H's store with a walk for each definition

-- For a defined name the walk to the point of its form. For an open one nothing of interest.
Ways : Nat → Set
Ways zero    = ⊤
Ways (suc n) = Ways n × List Nat

no-ways : (n : Nat) → Ways n
no-ways zero    = tt
no-ways (suc n) = no-ways n , []

data Found (n : Nat) : Set where
  cycle : List Nat → Found n
  store : Store n → Ways n → Found n

under : {n : Nat} → Maybe (Form n) → List Nat → Found n → Found (suc n)
under d w (cycle ns)  = cycle ns
under d w (store σ γ) = store (σ , d) (γ , w)

-- The newest name is replaced by its definition, so the walk starts from there.
starting : {n : Nat} → List Nat → Bool ⊎ Form n → List Nat → List Nat
starting w (inl _) ns = back w then ns
starting w (inr _) ns = ns

ending : {n : Nat} → List Nat → Bool ⊎ Form n → List Nat → List Nat
ending w (inl _) ns = ns then w
ending w (inr _) ns = ns

meet     : (n : Nat) → Store n → Ways n → Form n → Form n → List Nat → Found n
meet-top : (n : Nat) → Store n → Ways n → Maybe (Form n) → List Nat → Bool ⊎ Form n → Bool ⊎ Form n → List Nat → Found (suc n)
meet zero    σ       γ       (true  , nothing) (true  , nothing) ns = store tt tt
meet zero    σ       γ       (false , nothing) (false , nothing) ns = store tt tt
meet zero    σ       γ       (true  , nothing) (false , nothing) ns = cycle ns
meet zero    σ       γ       (false , nothing) (true  , nothing) ns = cycle ns
meet (suc n) (σ , d) (γ , w) f g ns = meet-top n σ γ d w (top n f) (top n g) ns
meet-top n σ γ (just h) w f           g           ns = under (just h) w (meet n σ γ (lower n h f) (lower n h g) (starting w f (ending w g ns)))
meet-top n σ γ nothing  w (inr f)     (inr g)     ns = under nothing w (meet n σ γ f g ns)
meet-top n σ γ nothing  w (inl p)     (inr g)     ns = store (σ , just (negated p g)) (γ , ns)
meet-top n σ γ nothing  w (inr f)     (inl q)     ns = store (σ , just (negated q f)) (γ , back ns)
meet-top n σ γ nothing  w (inl true)  (inl true)  ns = store (σ , nothing) (γ , w)
meet-top n σ γ nothing  w (inl false) (inl false) ns = store (σ , nothing) (γ , w)
meet-top n σ γ nothing  w (inl true)  (inl false) ns = cycle ns
meet-top n σ γ nothing  w (inl false) (inl true)  ns = cycle ns

-- The conditions in their order, the first of which has place `k`
tell-all  : (n : Nat) → Nat → Store n → Ways n → Problem n → Found n
tell-rest : (n : Nat) → Nat → Found n → Problem n → Found n
tell-all n k σ γ []       = store σ γ
tell-all n k σ γ (c ∷ cs) = tell-rest n (suc k) (meet n σ γ (fst (sides c)) (snd (sides c)) (k ∷ [])) cs
tell-rest n k (cycle ns)  cs = cycle ns
tell-rest n k (store σ γ) cs = tell-all n k σ γ cs

seek : (n : Nat) → Problem n → Found n
seek n ds = tell-all n 0 (start n) (no-ways n) ds

first : {A : Set} → Nat → List A → List A
first zero    cs       = []
first (suc k) []       = []
first (suc k) (c ∷ cs) = c ∷ first k cs

-- A closed walk may still begin and end with the same condition. It is left out at both ends, and the
-- shorter walk is taken if the checker accepts it.
less-ends : List Nat → List Nat
less-ends ns = by (size ns) ns (back ns)
  where
  by   : Nat → List Nat → List Nat → List Nat
  when : Bool → Nat → Nat → List Nat → List Nat → List Nat
  by (suc (suc n)) (x ∷ xs) (y ∷ ys) = when (same-nat x y) n x xs ys
  by n             xs       ys       = first n xs
  when true  n x xs ys = by n xs ys
  when false n x xs ys = first (suc (suc n)) (x ∷ xs)

shorter : {w : Nat} → Problem w → List Nat → Certificate
shorter ds ns = by (less-ends ns)
  where
  if : Bool → List Nat → List Nat
  if true  ms = ms
  if false ms = ns
  by : List Nat → List Nat
  by ms = if (check ds ms) ms

------------------------------------------------------------------------
-- 5. Blocks

-- What the search says: a certificate, or a tuple that the block shows. It always ends with one of them.
data Verdict (j : Nat) : Set where
  empty : Certificate → Verdict j
  shows : Val j → Verdict j

decide : {j : Nat} → Block j → Verdict j
decide {j} (block w s ds) = by (seek w ds)
  where
  by : Found w → Verdict j
  by (cycle ns)  = empty (shorter ds ns)
  by (store σ _) = shows (picked w j s (model w σ))

-- Only the first `k` conditions are read. Without a cycle among them nothing is claimed.
try : {j : Nat} → Nat → Block j → Maybe Certificate
try {j} k (block w s ds) = by (seek w (first k ds))
  where
  by : Found w → Maybe Certificate
  by (cycle ns)  = just (shorter ds ns)
  by (store _ _) = nothing

refutes : {j : Nat} → Block j → Certificate → Bool
refutes b ns = check (Block.says b) ns

-- Where CA27F's joint block has the equation of position `i`, the newest position first, and the conditions
-- of the two blocks
tie : Nat → Nat
tie i = i

left right : {j : Nat} → Block j → Block j → Nat → Nat
left  {j} a b i = j + i
right {j} a b i = j + (size (Block.says a) + i)
