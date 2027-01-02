{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38Q, closed cases, each computed by Agda. No module of the core imports this one.
module CA38Q.Controls where

open import Kics.Base
open import CA28O.Way using (all-on)
open import CA35B.Language
open import CA35Q.Caller using (Reply; complete; incomplete; unsupported)
open import CA36B.Guard using (target-only; when-decided)
open import CA37Q.Caller using (ordinary; solving)
open import CA38Q.Picked

-- Two guards, x up to 2
apart-pairs : Request
apart-pairs = not-both 1 0 ∷ not-both 2 2 ∷ []

-- x and y up to 2 and 7 as the target: the two rules see different things.
picks : (by-length 2 13 2 ≡ ordinary) × (by-target 2 13 2 ≡ solving target-only) × (by-length 2 7 16 ≡ solving when-decided) × (always 2 7 0 ≡ solving target-only)
picks = refl , refl , refl , refl

user : Pick → (r : Request) (b t c fuel : Nat) → Reply
user pick = ask pick 9 all-on []

complete-and-cut : (user always apart-pairs 2 5 0 9 ≡ complete ((3 , 0) ∷ [])) × (user by-length apart-pairs 2 5 0 9 ≡ complete ((3 , 0) ∷ []))
                 × (user always apart-pairs 2 7 1 2 ≡ incomplete []) × (user by-target apart-pairs 2 7 1 2 ≡ incomplete [])
complete-and-cut = refl , refl , refl , refl

-- Three pairs are too many with x up to 3, whatever is asked.
too-many : Request
too-many = not-both 1 0 ∷ not-both 2 0 ∷ not-both 3 3 ∷ []

never : (pick : Pick) (t c fuel : Nat) → ask pick 9 all-on [] too-many 3 t c fuel ≡ unsupported
never pick = always-refused 9 all-on [] pick too-many 3 refl refl
