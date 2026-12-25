{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19E, the part that runs: three numbers for a search whose successes still have
-- open bits. No completion is listed here. What is still enumerated is said at each
-- function. No proof is here.
module CA19E.Count where

open import Kics.Base
open import Kics.Bag using (each)
open import CA13H.Language using (Val; Problem)
open import CA13H.Store using (Form; Store)
open import CA15B.Program using (none)
open import CA15D.Rows using (Row; map)
import CA15D.Rows
open import CA15D.Answer using (Answer; answer; without; replaced)
open import CA18C.Spec using (Search)
open import CA18C.Regions using (Entry; answered; contradicted; failed; stopped; account; narrow; project)
open import CA18H.Lists using (_*_; total)

------------------------------------------------------------------------
-- 1. Completions. An open bit doubles the number, and a bit that is defined by older ones
-- keeps it. One step for each bit, and no list.

weight : (m : Nat) → Store m → Nat
weight zero    σ             = 1
weight (suc m) (σ , nothing) = weight m σ * 2
weight (suc m) (σ , just _)  = weight m σ

-- A success stands for the completions of its store, at whatever it shows. A
-- contradiction, a failure and a stopped path have none.
completions : {n k : Nat} → Entry n k → Nat
completions (answered _ (answer m σ _)) = weight m σ
completions (contradicted _)            = 0
completions (failed _)                  = 0
completions (stopped _ _ _)             = 0

-- The sum over the alternatives. This enumerates the paths of the search.
all-completions : {n k : Nat} → List (Entry n k) → Nat
all-completions = total completions

narrowed : (n k f : Nat) → Problem k → Search n k → List (Entry n k)
narrowed n k f cs t = map (narrow n k cs) (account n k f (none n) t)

------------------------------------------------------------------------
-- 2. Derivations: the successes that are left

derivation : {n k : Nat} → Entry n k → Nat
derivation (answered _ _)   = 1
derivation (contradicted _) = 0
derivation (failed _)       = 0
derivation (stopped _ _ _)  = 0

derivations : {n k : Nat} → List (Entry n k) → Nat
derivations = total derivation

------------------------------------------------------------------------
-- 3. Visible results, each with the number of completions behind it. An open bit that
-- nothing visible mentions is a factor. One that is mentioned is a choice of two. So this
-- enumerates the open bits that are SEEN, and no others.

Group : Nat → Set
Group k = Nat × Val k

double : {k : Nat} → Group k → Group k
double (w , v) = w * 2 , v

groups     : {k : Nat} (m : Nat) → Store m → Row m k → List (Group k)
groups-for : {k : Nat} (m : Nat) → Store m → Row (suc m) k → Maybe (Row m k) → List (Group k)
groups     zero    σ             r = (1 , CA15D.Rows.read zero _ r tt) ∷ []
groups {k} (suc m) (σ , just h)  r = groups m σ (replaced k h r)
groups {k} (suc m) (σ , nothing) r = groups-for m σ r (without k r)
groups-for     m σ r (just s) = map double (groups m σ s)
groups-for {k} m σ r nothing  = groups m σ (replaced k (false , nothing) r) ++ groups m σ (replaced k (true , nothing) r)

answer-groups : {k : Nat} → Answer k → List (Group k)
answer-groups (answer m σ r) = groups m σ r

-- The answer of CA18C shows the whole row. What counts as seen is only what the caller sees.
entry-groups : (n k : Nat) → Entry n k → List (Group k)
entry-groups n k (answered _ a)   = answer-groups (project n k a)
entry-groups n k (contradicted _) = []
entry-groups n k (failed _)       = []
entry-groups n k (stopped _ _ _)  = []

-- Any test on what is seen: the sum of the groups that pass.
unless : Bool → Nat → Nat
unless true  w = w
unless false w = 0

worth : {k : Nat} → (Val k → Bool) → List (Group k) → Nat
worth P = total λ g → unless (P (snd g)) (fst g)

tested : (n k : Nat) → (Val k → Bool) → List (Entry n k) → Nat
tested n k P = total λ e → worth P (entry-groups n k e)

-- What is seen at all, still with repetitions between alternatives.
seen : (n k : Nat) → List (Entry n k) → List (Val k)
seen n k es = each es λ e → map snd (entry-groups n k e)
