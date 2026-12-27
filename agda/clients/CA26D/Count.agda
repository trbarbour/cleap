{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26D, the part that runs. How many different tuples do some chosen positions of a block
-- show over all its solutions? CA19B tells the store about earlier decisions and repeated keys,
-- and CA24K's walk over the store counts the free classes that a chosen position depends on. The
-- same walk counts the free positions that none of them depends on. The solver is started once,
-- and no solution and no tuple is made. There is no proof here.
module CA26D.Count where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_)
open import Kics.Runtime using (Decisions)
open import CA13H.Language using (Val)
open import CA13H.Store using (Store)
open import CA14C.Program using (Keys ; Bits ; Guards ; Var ; look)
open import CA15A.Solve using (store)
open import CA15A.Translate using (age)
open import CA15D.Rows using (Row)
open import CA19B.Told using (told)
open import CA21J.Tuples using (Selection)
open import CA23F.Interval using (per-row)
open import CA24K.Classes using (as-row ; older ; mentions ; if-seen ; classes)

------------------------------------------------------------------------
-- 1. Which positions. The newest coordinate is last, and a position may be chosen twice.

Chosen : Nat → Nat → Set
Chosen n zero    = ⊤
Chosen n (suc j) = Chosen n j × Var n

-- What they show of a row
shown : (n j : Nat) → Chosen n j → Bits n → Val j
shown n zero    s       ρ = tt
shown n (suc j) (s , x) ρ = shown n j s ρ , look n ρ x

-- The same positions as names of the store
aged-choice : (n j : Nat) → Chosen n j → Selection n j
aged-choice n zero    s       = tt
aged-choice n (suc j) (s , x) = aged-choice n j s , age n x

------------------------------------------------------------------------
-- 2. The store of a block

block-store : (n : Nat) → Decisions → Keys n → Guards n → Maybe (Store n)
block-store n δ ks gs = store n (told n δ ks ++ gs)

-- 2 to a number. CA24K's `twice^` makes each half anew in compiled code, so it takes as many
-- steps as its result says. This one takes as many as its argument says.
double^ : Nat → Nat
double^ zero    = 1
double^ (suc c) = 2 * double^ c

if-any : Maybe Nat → Nat
if-any nothing  = 0
if-any (just c) = double^ c

-- `nothing`: no row passes. That isn't the same as no class, which leaves one tuple.
classes-in : (n j : Nat) → Chosen n j → Maybe (Store n) → Maybe Nat
classes-in n j s nothing  = nothing
classes-in n j s (just σ) = just (classes n j σ (as-row n j (aged-choice n j s)))

seen-classes : (n j : Nat) → Chosen n j → Decisions → Keys n → Guards n → Maybe Nat
seen-classes n j s δ ks gs = classes-in n j s (block-store n δ ks gs)

different-tuples : (n j : Nat) → Chosen n j → Decisions → Keys n → Guards n → Nat
different-tuples n j s δ ks gs = if-any (seen-classes n j s δ ks gs)

------------------------------------------------------------------------
-- 3. Three factors, kept apart. The number of tuples is the first one alone.

unless-seen : Bool → Nat → Nat
unless-seen true  c = c
unless-seen false c = suc c

-- The free positions that no coordinate depends on
hidden : (w j : Nat) → Store w → Row w j → Nat
hidden zero    j σ             r = zero
hidden (suc w) j (σ , just h)  r = hidden w j σ (older w j h r)
hidden (suc w) j (σ , nothing) r = unless-seen (mentions w j r) (hidden w j σ (older w j (false , nothing) r))

record Factors : Set where
  constructor factors
  field
    seen    : Nat   -- free classes in the tuple:    2 to this many different tuples
    unseen  : Nat   -- free classes outside of it:   2 to this many solutions for each, on the average
    outside : Nat   -- requested keys not drawn:     so many assignments of the caller for each solution
open Factors public

module _ (m : Nat) (ws : Keys m) (n j : Nat) (s : Chosen n j) (δ : Decisions) (ks : Keys n) where

  factors-in : Maybe (Store n) → Maybe Factors
  factors-in nothing  = nothing
  factors-in (just σ) = just (factors (classes n j σ r) (hidden n j σ r) (per-row m ws n δ ks))
    where r = as-row n j (aged-choice n j s)

  counted : Guards n → Maybe Factors
  counted gs = factors-in (block-store n δ ks gs)

tuples solutions assignments : Maybe Factors → Nat
tuples      nothing                = 0
tuples      (just (factors c h w)) = double^ c
solutions   nothing                = 0
solutions   (just (factors c h w)) = double^ (c + h)
assignments nothing                = 0
assignments (just (factors c h w)) = double^ (c + h) * w
