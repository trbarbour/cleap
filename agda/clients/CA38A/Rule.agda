{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38A: a second rule that picks the search before it runs, beside CA37Q's. It looks at the target too. Like
-- every strategy it leaves CA37Q's reply as it is, whatever the solver may spend. So it can only cost time.
module CA38A.Rule where

open import Agda.Builtin.Nat using (_<_; _*_)
open import Kics.Base
open import Kics.Bag using (sym; trans)
open import Kics.Runtime using (Supply)
open import CA15E.Assignments using (Assignment)
open import CA35B.Language using (Request)
open import CA35Q.Caller using (Reply)
open import CA36B.Guard using (Help; target-only; when-decided)
open import CA37A.Select using (Route; names; guard; no-route)
import CA37B.Caller as Landed
open import CA37Q.Caller
open import CA37Q.Wide using (wide)

------------------------------------------------------------------------
-- 1. What runs

one : Bool → Nat
one true  = 1
one false = 0

-- How many of the numbers 0, 1, .. m are counted, each as often as `h` says?
total : Nat → (Nat → Nat) → Nat
total zero    h = h 0
total (suc m) h = h (suc m) + total m h

-- Is x + 2 y + 3 z + 1 the target for some z up to c, apart from the remainder by 3?
reaches : (t c x y : Nat) → Bool
reaches t c x y = by (x + (y + y))
  where
  by : Nat → Bool
  by n = (n < t) && (t < suc (suc (n + 3 * c)))

-- The pairs that can reach the target, whatever the request says
open-pairs : (b t c : Nat) → Nat
open-pairs b t c = total b λ x → total x λ y → one (reaches t c x y)

-- The ordinary search takes time in about the square of z's bound, and the solver in about the pairs that are
-- open. The form and the number 3 were fitted on training requests (report, section 3).
aimed : (b t c : Nat) → Strategy
aimed b t c = by (3 * suc (open-pairs b t c) < suc (suc c * suc c))
  where
  by : Bool → Strategy
  by true  = solving target-only
  by false = ordinary

ask-aimed : (k : Nat) (p : Assignment) (s : Supply) (r : Request) (b t c fuel : Nat) → Reply
ask-aimed k p s r b t c fuel = ask-by k p s (aimed b t c) r b t c fuel

------------------------------------------------------------------------
-- 2. What is proved

module _ (k : Nat) (p : Assignment) (s : Supply) (r : Request) (b t c fuel : Nat) where

  -- The reply is that of CA37Q's caller, at every fuel.
  same-as-before : ask-aimed k p s r b t c fuel ≡ ask k p s r b t c fuel
  same-as-before = no-difference k p s (aimed b t c) (chosen c) r b t c fuel

  -- So it has the wanted rows, or stands for a proof that no one guard says the request.
  aimed-kept : Landed.Promise when-decided k p s r b t c (ask-aimed k p s r b t c fuel)
  aimed-kept = kept when-decided k p s (aimed b t c) r b t c fuel

-- What the solver may spend and what it is told at the start don't change a reply, with any two strategies.
any-budget : (k k′ : Nat) (p p′ : Assignment) (s : Supply) (σ τ : Strategy) (r : Request) (b t c fuel : Nat) → ask-by k p s σ r b t c fuel ≡ ask-by k′ p′ s τ r b t c fuel
any-budget k k′ p p′ s σ τ r b t c fuel =
  trans (no-difference k p s σ ordinary r b t c fuel) (trans (plain (wide r b)) (no-difference k′ p′ s ordinary τ r b t c fuel))
  where
  plain : (q : Route) → carry k p s ordinary q b t c fuel ≡ carry k′ p′ s ordinary q b t c fuel
  plain (names l)     = refl
  plain (guard u v l) = refl
  plain no-route      = refl
