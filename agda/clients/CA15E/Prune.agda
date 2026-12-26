{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA15E, what runs: a depth-first search that keeps CA13H's store beside its
-- decisions and skips a subtree that the store refutes. A skipped subtree isn't lost.
-- It goes into the report, because its status isn't known.
--
-- A context has `n` Boolean unknowns, and `key` is the choice that an unknown is read
-- by. Two unknowns may have the same key.
module CA15E.Prune where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import CA13H.Language
open import CA13H.Store using (Store; start; tell)
open import CA13H.Query using (Progress; solved; contradictory; stopped; run)

------------------------------------------------------------------------
-- A tree with hints. `under cs h` promises that every success in `h` satisfies `cs`.
-- What the promise means is `Sound.Justified`. The search doesn't check it.

data Hinted (n : Nat) (A : Set) : Set where
  ret    : A → Hinted n A
  choice : ID → Hinted n A → Hinted n A → Hinted n A
  fail   : Hinted n A
  under  : Problem n → Hinted n A → Hinted n A

-- The tree that the reference searches
erase : {n : Nat} {A : Set} → Hinted n A → Tree A
erase (ret v)        = ret v
erase (choice i l r) = choice i (erase l) (erase r)
erase fail           = fail
erase (under _ h)    = erase h

------------------------------------------------------------------------
-- What the solver knows: a store, and the constraints that it was told of and hasn't
-- looked at.

record Known (n : Nat) : Set where
  constructor known
  field
    store : Store n
    owed  : Problem n
open Known public

nothing-known : (n : Nat) → Known n
nothing-known n = known (start n) []

-- `k` is the budget: how many constraints one check may look at.
data Checked (n : Nat) : Set where
  refuted : Checked n
  open-as : Known n → Checked n

result : {n : Nat} → Progress n → Checked n
result (solved σ)     = open-as (known σ [])
result contradictory  = refuted
result (stopped σ cs) = open-as (known σ cs)

check : (n k : Nat) → Known n → Problem n → Checked n
check n k s cs = result (run n k (store s) (owed s ++ cs))

-- How many constraints a check does look at
looks      : (n k : Nat) → Store n → Problem n → Nat
looks-rest : (n k : Nat) → Maybe (Store n) → Problem n → Nat
looks n k       σ []       = zero
looks n zero    σ (c ∷ cs) = zero
looks n (suc k) σ (c ∷ cs) = suc (looks-rest n k (tell n σ c) cs)
looks-rest n k nothing  cs = zero
looks-rest n k (just σ) cs = looks n k σ cs

------------------------------------------------------------------------
-- What a decision tells: a binding for each unknown with that key

vars : (n : Nat) → List (Var n)
vars zero    = []
vars (suc n) = inl tt ∷ olders (vars n)
  where
  olders : List (Var n) → List (Var (suc n))
  olders []       = []
  olders (x ∷ xs) = inr x ∷ olders xs

add : {A : Set} → Bool → A → List A → List A
add true  x xs = x ∷ xs
add false x xs = xs

bindings : {n : Nat} → (Var n → ID) → ID → Bool → List (Var n) → Problem n
bindings key i b []       = []
bindings key i b (x ∷ xs) = add (sameID (key x) i) (x is b) (bindings key i b xs)

------------------------------------------------------------------------
-- The report

record Skip (n : Nat) (A : Set) : Set where
  constructor skip
  field
    fuel      : Nat
    decisions : Decisions
    subtree   : Hinted n A
open Skip public

record Report (n : Nat) (A : Set) : Set where
  constructor report
  field
    found   : List A
    walked  : Status           -- of the part that was searched
    skipped : List (Skip n A)
    visits  : Nat              -- nodes of the tree that were visited
    looked  : Nat              -- constraints that the solver looked at
open Report public

beside : {n : Nat} {A : Set} → Report n A → Report n A → Report n A
beside (report xs p us a c) (report ys q ws b d) = report (xs ++ ys) (both p q) (us ++ ws) (a + b) (c + d)

-- Step CA20H. A report is a record. Where `visit` is applied to the rest of the search,
-- this Agda compiles it by writing that search once for each field, and each field that is
-- used then searches again. `once` keeps the call whole, and is only application in a
-- proof. No proof can see the difference, so ca20h/run.py counts it, by hand.
private
  once : {A B : Set} → (A → B) → A → B
  once f x = f x

visit : {n : Nat} {A : Set} → Report n A → Report n A
visit (report xs p us a c) = report xs p us (suc a) c

look-at : {n : Nat} {A : Set} → Nat → Report n A → Report n A
look-at m (report xs p us a c) = report xs p us a (m + c)

------------------------------------------------------------------------
-- The number of unknowns whose key is still open

if-open : Maybe Bool → Nat → Nat
if-open nothing  c = suc c
if-open (just _) c = c

opens : (n : Nat) → (Var n → ID) → Decisions → Nat
opens zero    key δ = zero
opens (suc n) key δ = if-open (decided (key (inl tt)) δ) (opens n (λ x → key (inr x)) δ)

at-most : Nat → Nat → Bool
at-most zero    b       = true
at-most (suc a) zero    = false
at-most (suc a) (suc b) = at-most a b

-- What is known of a status
data Told : Set where
  it-is     : Status → Told
  not-known : Told

tells : Status → Bool → Told
tells cut       _     = it-is cut
tells exhausted true  = it-is exhausted
tells exhausted false = not-known

module _ (n : Nat) (key : Var n → ID) (k : Nat) {A : Set} where

  told : ID → Bool → Problem n
  told i b = bindings key i b (vars n)

  prune  : Nat → Decisions → Known n → Hinted n A → Report n A
  pruneC : Maybe Bool → Nat → Decisions → Known n → ID → Hinted n A → Hinted n A → Report n A
  -- Before a branch is entered, and at a hint
  enter  : Nat → Decisions → Known n → Problem n → Hinted n A → Report n A
  enterC : Checked n → Nat → Decisions → Hinted n A → Report n A
  prune m δ s (ret v)        = report (v ∷ []) exhausted [] 1 0
  prune m δ s (choice i l r) = once visit (pruneC (decided i δ) m δ s i l r)
  prune m δ s fail           = report [] exhausted [] 1 0
  prune m δ s (under cs h)   = enter m δ s cs h
  pruneC (just false) m       δ s i l r = prune m δ s l
  pruneC (just true)  m       δ s i l r = prune m δ s r
  pruneC nothing      zero    δ s i l r = report [] cut [] 0 0
  pruneC nothing      (suc m) δ s i l r =
    beside (enter m ((i , false) ∷ δ) s (told i false) l) (enter m ((i , true) ∷ δ) s (told i true) r)
  enter m δ s cs h = look-at (looks n k (store s) (owed s ++ cs)) (enterC (check n k s cs) m δ h)
  enterC refuted     m δ h = report [] exhausted (skip m δ h ∷ []) 0 0
  enterC (open-as s) m δ h = prune m δ s h

  ------------------------------------------------------------------------
  -- The status. A skipped subtree with fuel for every unknown that is still open can't
  -- be cut, if the tree reads nothing but unknowns. That is a cheap test.

  ample : Skip n A → Bool
  ample u = at-most (opens n key (decisions u)) (fuel u)

  all-ample : List (Skip n A) → Bool
  all-ample []       = true
  all-ample (u ∷ us) = ample u && all-ample us

  -- What is known of the reference's status without any more search
  status-known : Report n A → Told
  status-known R = tells (walked R) (all-ample (skipped R))

  -- The rest is settled by the reference itself, and only where the test fails.
  settle-one : Bool → Skip n A → Status
  settle-one true  u = exhausted
  settle-one false u = status (search (fuel u) (decisions u) (erase (subtree u)))

  settle : List (Skip n A) → Status
  settle []       = exhausted
  settle (u ∷ us) = both (settle-one (ample u) u) (settle us)

  finish : Report n A → Outcome A
  finish R = outcome (found R) (both (walked R) (settle (skipped R)))
