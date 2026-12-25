{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19C, the part that runs. `Kics.Runtime.search` returns values, not the regions
-- that they come from. Here a region is supplied for each position of its list: from
-- CA15B's account, or by the program itself, whose leaves note what was read (`noted`).
-- No proof is here.
module CA19C.Noted where

open import Kics.Base
open import Kics.Bag using (each)
open import CA13H.Language using (Problem)
open import CA15B.Program using (Lazy; leaf; dead; read; Partial; put)
open import CA15B.Regions using (Path; answer; failure; waiting; paths)
open import CA15D.Rows using (map)
open import CA18C.Spec
open import CA18C.Regions
open import CA18C.Whole using (tagged-rows)

private variable
  A : Set

-- A success: what the path has read, and its value. The first part is the evidence that a
-- value by itself doesn't have.
Success : Nat → Set → Set
Success n A = Partial n × A

success : {n : Nat} → Path n A → List (Success n A)
success (σ , answer a)  = (σ , a) ∷ []
success (_ , failure)   = []
success (_ , waiting _) = []

successes : {n : Nat} → List (Path n A) → List (Success n A)
successes ps = each ps success

-- One region for each answer of a search with fuel f, in the same order
regions : (n f : Nat) → Partial n → Lazy n A → List (Partial n)
regions n f σ t = map fst (successes (paths n f σ t))

attach : {R : Set} → List R → List A → List (R × A)
attach (r ∷ rs) (a ∷ as) = (r , a) ∷ attach rs as
attach _        _        = []

-- The same program, which returns its region with each value. So the runtime's own answers
-- have the evidence.
noted : (n : Nat) → Partial n → Lazy n A → Lazy n (Success n A)
noted n σ (leaf a)     = leaf (σ , a)
noted n σ dead         = dead
noted n σ (read i l r) = read i (noted n (put n i false σ) l) (noted n (put n i true σ) r)

------------------------------------------------------------------------
-- Two ways to read out such a list: narrow each success by the conditions and read out
-- once, or list all rows first and filter

success-entry : (n k : Nat) → Success n (Shown n k) → Entry n k
success-entry n k (σ , s) = answered σ (translated n k σ s)

narrowed : (n k : Nat) → Problem k → List (Success n (Shown n k)) → List (Entry n k)
narrowed n k cs = map (λ z → narrow n k cs (success-entry n k z))

narrow-then-read : (n k : Nat) → Problem k → List (Success n (Shown n k)) → List (Tagged n k)
narrow-then-read n k cs zs = each (narrowed n k cs zs) (tagged-rows n k)

rows-of : (n k : Nat) → Success n (Shown n k) → List (Tagged n k)
rows-of n k (σ , s) = expand n k (σ , answer s)

expand-then-filter : (n k : Nat) → Problem k → List (Success n (Shown n k)) → List (Tagged n k)
expand-then-filter n k cs zs = filtered n k cs (each zs (rows-of n k))

------------------------------------------------------------------------
-- What the stopped paths of an account find with g more units of fuel

later-of : (n g : Nat) → Path n A → List (Success n A)
later-of n g (σ , answer _)  = []
later-of n g (σ , failure)   = []
later-of n g (σ , waiting u) = successes (paths n g σ u)

-- Put behind all that was found before
appended : (n f g : Nat) → Partial n → Lazy n A → List (Success n A)
appended n f g σ t = successes (paths n f σ t) ++ each (paths n f σ t) (later-of n g)
