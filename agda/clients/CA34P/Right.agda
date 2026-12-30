{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34P, the theorems. A number that comes with its proof gives the very route that CA19F reads back (1). So
-- each client gives the ordinary search's outcome, for every offer (2). There is at most one such number, and
-- none if the target isn't known (3).
module CA34P.Right where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime hiding (run)
open import Kics.Types using (Natᴸ ; Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ ; valueᴸ)
open import Meaning.Demand using (Ctx ; nat ; _⊗_ ; Exp)
open import Search.Programs using (numᴸ)
open import CA15E.Assignments using (Assignment)
import CA19F.Client as Installed
open import CA19F.ClientRight using (outcome-right)
open import CA19F.Package using (Offer ; checked ; ordinary ; Package ; Route ; hints-for ; route-for ; route ; tree)
open import CA19F.Program using (at-test ; numeral? ; suc-of)
open import CA20F.Use using (the-sum's)
open import CA23Q.Right using (outcome-one)
open import CA23Q.Use using (whole-one)
open import CA24P.Package using (both-indexes)
open import CA28O.Preset using (route-after ; tree-after)
open import CA32Q.Join using (capped ; ask-capped)
open import CA32Q.Right using (ask-capped-right)
open import CA34P.Target

------------------------------------------------------------------------
-- 1. THE SAME ROUTE

read-back : (n : Nat) → numeral? (numᴸ n) ≡ just n
read-back zero    = refl
read-back (suc n) = cong suc-of (read-back n)

module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} where

  same-route : (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) (t : Target o γ) → route-with o s γ t ≡ route o s γ
  same-route (ordinary _) s γ _       = refl
  same-route (checked p)  s γ (n , h) = sym (cong (λ a → route-for a (at-test (Package.program p) s γ)) (trans (cong numeral? h) (read-back n)))

  ----------------------------------------------------------------------
  -- 2. THE SAME OUTCOME

  module _ (k m : Nat) (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) (t : Target o γ) where

    as-capped : (n c : Nat) (g : Assignment) (δ : Decisions) → ask-capped-with k m o s γ t n c g δ ≡ ask-capped k m n c g o s γ δ
    as-capped n c g δ = cong (λ r → capped k m n c g (route-after δ r) (tree-after δ (tree o s γ))) (same-route o s γ t)

    capped-with-right : (n c : Nat) (g : Assignment) (δ : Decisions) → ask-capped-with k m o s γ t n c g δ ≡ search m δ (tree o s γ)
    capped-with-right n c g δ = trans (as-capped n c g δ) (ask-capped-right k m n c g o s γ δ)

    one-with-right : ask-one-with k m o s γ t ≡ search m [] (tree o s γ)
    one-with-right = trans (cong (λ r → whole-one k m both-indexes the-sum's r (tree o s γ)) (same-route o s γ t)) (outcome-one k m both-indexes the-sum's o s γ)

    as-installed : ask-installed-with k m o s γ t ≡ Installed.ask k m o s γ
    as-installed = cong (λ r → Installed.whole k m r (tree o s γ)) (same-route o s γ t)

    installed-with-right : ask-installed-with k m o s γ t ≡ search m [] (tree o s γ)
    installed-with-right = trans as-installed (outcome-right k m o s γ)

  ----------------------------------------------------------------------
  -- 3. No other number fits.

  one-target : (p : Package e f) (γ : Envᴸ Δ) (t u : Target (checked p) γ) → fst t ≡ fst u
  one-target p γ (n , h) (j , i) = once (trans (sym (read-back n)) (trans (cong numeral? (trans (sym h) i)) (read-back j)))
    where
    once : {a b : Nat} → just a ≡ just b → a ≡ b
    once {a} e = cong (λ { (just x) → x ; nothing → a }) e

  -- Where CA19F has no hints there is nothing to give.
  no-target : (p : Package e f) (γ : Envᴸ Δ) → numeral? (valueᴸ (Package.owed p) γ) ≡ nothing → Target (checked p) γ → ⊥
  no-target p γ h (n , i) = by (trans (sym (read-back n)) (trans (cong numeral? (sym i)) h))
    where
    by : just n ≡ nothing → ⊥
    by ()
