{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36B: the guarded query with a solver of its own. CA35B's `except` is `bundle` with "x is u and
-- y is v" behind the test. CA19F's producer has no package for it, and stays as it is. But CA18B's hints
-- take any pair behind the test. So here the package of `bundle` lends its test, its places and its
-- numbers, and the guarded pair stands behind it. The tree is that of the generated `except`.
module CA36B.Guard where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run)
open import Kics.Types
open import Kics.Examples using (_+ᴸ_)
open import Search.Programs using (numᴸ)
open import CA15E.Prune using (Hinted; erase; opens; at-most)
open import CA18B.Hints using (size; key; hinted; items)
open import CA18B.Justified using (erased; justified)
open import CA19F.Program using (Point; point)
open import CA20F.Support using (support)
open import CA27B.Right using (guard-at)
open import CA35A.Settling using (the-test; X; Y; Z)
open import CA35B.Except
open import CA35B.Guarded using (except-at)
open import CA36B.Forced
open import CA36B.Walk

------------------------------------------------------------------------
-- 1. The test of `bundle` with the guarded pair behind it

-- The places of the calls behind the test, in the order of `except`
at-guard at-both at-x at-y at-sum : Supply → Supply
at-guard s = left (left (right (right (right (right (right s))))))
at-both  s = left (left (right (left (right (right (right (right (right s))))))))
at-x     s = left (left (right (left (right (left (right (right (right (right (right s))))))))))
at-y     s = left (left (right (right (left (right (left (right (right (right (right (right s)))))))))))
at-sum   s = left (left (left (right (right (left (right (right (right (right (right s))))))))))

module _ (s : Supply) (b t c u v : Nat) where

  -- How far the draws are from u and v
  distance : Natᴸ
  distance = (at-both s +ᴸ apartᴸ (at-x s) (X s b t c) (numᴸ u)) (apartᴸ (at-y s) (Y s b t c) (numᴸ v))

  the-pair behind-it : Pairᴸ
  the-pair  = pairᴸ ((at-sum s +ᴸ X s b t c) (Y s b t c)) (Z s b t c)
  behind-it = unless-zeroᴸ (at-guard s) distance the-pair

  the-point : Point
  the-point = record (the-test s b t c) { after = behind-it }

  -- Agda compares the places. It's the generated tree.
  same-tree : guard-at t the-point ≡ except-at s b t c u v
  same-tree = refl

  -- The keys of the sum are the solver's unknowns.
  with-hints : (ks : List ID) → Hinted (size ks) (Nat × Nat)
  with-hints = hinted (Point.sum the-point) t (Point.numbers the-point) (Point.after the-point)

  hints-gone : (ks : List ID) → erase (with-hints ks) ≡ except-at s b t c u v
  hints-gone ks = trans (erased (Point.sum the-point) (Point.supply the-point) t (Point.numbers the-point) (Point.after the-point) ks) same-tree

------------------------------------------------------------------------
-- 2. What a user runs

-- Who helps: the solver for the target alone, the exclusion once the decisions force it, or the exclusion
-- once the decisions and what the solver has settled force it.
data Help : Set where
  target-only when-decided when-known : Help

stored : Help → Bool
stored when-known = true
stored _         = false

dead-by : Help → (X Y : Natᴸ) (u v : Nat) → Decisions → Bool
dead-by target-only X Y u v δ = false
dead-by _           X Y u v δ = forced X Y u v δ

private
  -- Only application in a proof. The compiled program makes the argument once (CA20H).
  once : {A B : Set} → (A → B) → A → B
  once f x = f x

-- `h` is who helps, `k` the solver's budget and `m` the fuel.
module _ (h : Help) (k m : Nat) (s : Supply) (b t c u v : Nat) (δ : Decisions) where

  made-with : (ks : List ID) → Made (size ks) (Nat × Nat)
  made-with ks = Search.start-from (size ks) (key ks) k (stored h) (dead-by h (X s b t c) (Y s b t c) u v) m δ (with-hints s b t c u v ks)

  private
    settled-on : List ID → Outcome (Nat × Nat)
    settled-on ks = finished (at-most (opens (size ks) (key ks) δ) m) ks (made-with ks)

  guard-made : Made (size (support (the-point s b t c u v))) (Nat × Nat)
  guard-made = made-with (support (the-point s b t c u v))

  ask-guard : Outcome (Nat × Nat)
  ask-guard = once settled-on (support (the-point s b t c u v))
