{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37B, closed cases, each computed by Agda. No other module imports this one.
module CA37B.Controls where

open import Kics.Base
open import Kics.Runtime using (_≤_)
open import CA28O.Way using (all-on)
open import CA35B.Language
open import CA35Q.Caller using (Reply; complete; incomplete; unsupported)
open import CA36B.Guard using (when-known)
import CA36Q.Caller as Landed
open import CA37B.Caller
open import CA37B.Choose
open import CA36A.Wider using (Single; u; v)

landed user : (r : Request) (b t c fuel : Nat) → Reply
landed = Landed.ask when-known 9 all-on []
user   = ask when-known 9 all-on []

-- "y isn't 1" with x up to 2 has no written exclusion.
only-here : (landed (y-differs 1 ∷ []) 2 7 0 9 ≡ unsupported) × (user (y-differs 1 ∷ []) 2 7 0 9 ≡ complete ((4 , 0) ∷ []))
          × (user (y-differs 1 ∷ []) 2 5 0 9 ≡ complete [])
only-here = refl , refl , refl

-- A cut
cut-off : (user (y-differs 1 ∷ []) 2 7 1 3 ≡ incomplete ((4 , 0) ∷ [])) × (user (y-differs 1 ∷ []) 2 7 0 0 ≡ incomplete [])
cut-off = refl , refl

-- What CA36Q supports is as it was.
before : user (not-both 2 1 ∷ not-both 1 1 ∷ []) 2 7 0 9 ≡ landed (not-both 2 1 ∷ not-both 1 1 ∷ []) 2 7 0 9
before = refl

-- Two pairs in different branches, (1 , 0) and (2 , 2), are still too much for one guard.
still-beyond : user (not-both 1 0 ∷ not-both 2 2 ∷ []) 2 7 0 9 ≡ unsupported
still-beyond = refl

-- x is 0 and x is 1: refused before, and now there are no rows.
contradicted : (landed (x-equals 0 ∷ x-equals 1 ∷ []) 2 4 1 9 ≡ unsupported) × (user (x-equals 0 ∷ x-equals 1 ∷ []) 2 4 1 9 ≡ complete [])
contradicted = refl , refl

------------------------------------------------------------------------
-- Requests of the same meaning

at-pair : {r : Request} {b : Nat} → Route r b → Maybe (Nat × Nat)
at-pair (selected (by-guard u v _ _ _ _ , _)) = just (u , v)
at-pair (selected _)                          = nothing
at-pair (beside g)                            = just (u g , v g)
at-pair (beyond _)                            = nothing

-- The same two pairs are out, and the guards differ.
two-guards : (at-pair (choose (y-not-less 1 ∷ not-both 2 0 ∷ []) 2) ≡ just (2 , 0)) × (at-pair (choose (not-both 2 1 ∷ not-both 2 0 ∷ []) 2) ≡ just (2 , 1))
two-guards = refl , refl

-- "y isn't 1", also written as two exclusions
alike : Alike 2 (meant (y-differs 1 ∷ [])) (meant (not-both 1 1 ∷ not-both 2 1 ∷ []))
alike 0 0 _ _ = refl
alike 1 0 _ _ = refl
alike 1 1 _ _ = refl
alike 2 0 _ _ = refl
alike 2 1 _ _ = refl
alike 2 2 _ _ = refl
alike 0 (suc y) _ ()
alike 1 (suc (suc y)) _ ()
alike 2 (suc (suc (suc y))) _ ()
alike (suc (suc (suc x))) y () _

one-reply : (t c fuel : Nat) → (4 + (c + 0)) ≤ fuel → user (y-differs 1 ∷ []) 2 t c fuel ≡ user (not-both 1 1 ∷ not-both 2 1 ∷ []) 2 t c fuel
one-reply t c fuel e = same-answer when-known 9 all-on [] (y-differs 1 ∷ []) (not-both 1 1 ∷ not-both 2 1 ∷ []) 2 t c alike fuel e
