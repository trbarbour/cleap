{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18C, the part that runs: a success of the lazy search as an answer of CA15D with
-- open unknowns, before anything is projected away; and the account of a whole search.
-- No operation here lists a row. No proof is here.
module CA18C.Regions where

open import Kics.Base
open import Kics.Bag using (each)
open import CA13H.Language using (Var; Atom; _is_; _≐_; _≢_; Problem)
open import CA13H.Store using (Form; Store)
open import CA15B.Program using (Partial; Lazy; none) renaming (Var to Bit)
open import CA15B.Regions using (Path; answer; failure; waiting; paths)
open import CA15D.Rows using (Row; map)
import CA15D.Answer as A
open A using (Answer; refine; view; older-all)
open import CA18C.Spec using (Shows; Shown; Search)

------------------------------------------------------------------------
-- The bits of a region as unknowns of a store. The first bit is the OLDEST unknown. So
-- both studies list `false` before `true` with the first bit slowest, and no permutation
-- is needed.

embed : (n : Nat) → Var n → Var (suc n)
embed (suc n) (inl _) = inl tt
embed (suc n) (inr x) = inr (embed n x)

oldest : (n : Nat) → Var (suc n)
oldest zero    = inl tt
oldest (suc n) = inr (oldest n)

place : (n : Nat) → Bit n → Var n
place (suc n) (inl _) = oldest n
place (suc n) (inr i) = embed n (place n i)

embed-form : (n : Nat) → Form n → Form (suc n)
embed-form n (p , nothing) = p , nothing
embed-form n (p , just x)  = p , just (embed n x)

embed-def : (n : Nat) → Maybe (Form n) → Maybe (Form (suc n))
embed-def n nothing  = nothing
embed-def n (just f) = just (embed-form n f)

-- A bit that was read is defined by its value. One that wasn't read stays open.
constant : {n : Nat} → Maybe Bool → Maybe (Form n)
constant nothing  = nothing
constant (just b) = just (b , nothing)

below : (n : Nat) → Maybe Bool → Store n → Store (suc n)
below zero    m σ       = tt , constant m
below (suc n) m (σ , d) = below n m σ , embed-def n d

region : (n : Nat) → Partial n → Store n
region zero    _       = tt
region (suc n) (m , σ) = below n m (region n σ)

------------------------------------------------------------------------
-- The answer before projection: all n bits, and on top of them the k visible ones

form : (n : Nat) → Shows n → Form n
form n (p , nothing) = p , nothing
form n (p , just i)  = p , just (place n i)

itself : (n : Nat) → Row n n
itself zero    = tt
itself (suc n) = older-all n (itself n) , (false , just (inl tt))

all-shown : (n k : Nat) → Shown n k → Row n (k + n)
all-shown n zero    s       = itself n
all-shown n (suc k) (s , f) = all-shown n k s , form n f

translated : (n k : Nat) → Partial n → Shown n k → Answer (k + n)
translated n k σ s = A.answer n (region n σ) (all-shown n k s)

-- A caller's condition speaks of visible bits only.
top-var : (n k : Nat) → Var k → Var (k + n)
top-var n (suc k) (inl _) = inl tt
top-var n (suc k) (inr x) = inr (top-var n k x)

on-top : (n k : Nat) → Atom k → Atom (k + n)
on-top n k (x is b) = top-var n k x is b
on-top n k (x ≐ y)  = top-var n k x ≐ top-var n k y
on-top n k (x ≢ y)  = top-var n k x ≢ top-var n k y

restrict      : {j : Nat} → Problem j → Answer j → Maybe (Answer j)
restrict-rest : {j : Nat} → Problem j → Maybe (Answer j) → Maybe (Answer j)
restrict []       a = just a
restrict (c ∷ cs) a = restrict-rest cs (refine c a)
restrict-rest cs nothing  = nothing
restrict-rest cs (just a) = restrict cs a

-- The projection: the visible bits alone.
tops : (n k : Nat) → Row (k + n) k
tops n zero    = tt
tops n (suc k) = older-all k (tops n k) , (false , just (inl tt))

project : (n k : Nat) → Answer (k + n) → Answer k
project n k = view (tops n k)

------------------------------------------------------------------------
-- The account of a search. The four kinds are kept apart, and each has its tag. A stopped
-- path keeps the program that is left and the conditions that it still owes.

data Entry (n k : Nat) : Set where
  answered     : Partial n → Answer (k + n) → Entry n k
  contradicted : Partial n → Entry n k                       -- it was a success, and a condition refused all its rows
  failed       : Partial n → Entry n k                       -- the program failed there
  stopped      : Partial n → Search n k → Problem k → Entry n k

entry : (n k : Nat) → Path n (Shown n k) → Entry n k
entry n k (σ , answer s)  = answered σ (translated n k σ s)
entry n k (σ , failure)   = failed σ
entry n k (σ , waiting u) = stopped σ u []

account : (n k f : Nat) → Partial n → Search n k → List (Entry n k)
account n k f σ t = map (entry n k) (paths n f σ t)

answered? : {n k : Nat} → Partial n → Maybe (Answer (k + n)) → Entry n k
answered? σ nothing  = contradicted σ
answered? σ (just a) = answered σ a

narrow : (n k : Nat) → Problem k → Entry n k → Entry n k
narrow n k cs (answered σ a)       = answered? σ (restrict (map (on-top n k) cs) a)
narrow n k cs (contradicted σ)     = contradicted σ
narrow n k cs (failed σ)           = failed σ
narrow n k cs (stopped σ u owed)   = stopped σ u (owed ++ cs)

-- More fuel for what was stopped. What comes out is narrowed by what was owed.
onward : (n k g : Nat) → Entry n k → List (Entry n k)
onward n k g (stopped σ u owed) = map (narrow n k owed) (account n k g σ u)
onward n k g e                  = e ∷ []

tag : {n k : Nat} → Entry n k → Partial n
tag (answered σ _)   = σ
tag (contradicted σ) = σ
tag (failed σ)       = σ
tag (stopped σ _ _)  = σ
