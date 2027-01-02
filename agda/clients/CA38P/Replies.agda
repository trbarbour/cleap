{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38P: the replies. CA37A's and CA37Q's callers run the cheap route, and with the three public statements alone they have the replies of CA36Q's
-- and CA37B's callers, at every fuel. Once a route is known, the landed theorems about it (`same-carry`) are public.
module CA38P.Replies where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (Supply)
open import CA15E.Assignments using (Assignment)
open import CA36A.Select using (Refusal; Selected; select)
open import CA35B.Language using (Request; by-names; by-guard; no-way)
open import CA36B.Guard using (Help)
import CA36Q.Caller as Names-and-exclusions
import CA37A.Caller as Cheap
open import CA37A.Select using (no-route; quick; route-of)
import CA37B.Caller as Every-pair
open import CA37B.Choose using (Beyond; beyond; beside; selected; choose) renaming (Route to Proved)
open import CA37B.Rows using (Enough)
import CA37Q.Caller as Cheap-and-wide
open import CA37Q.Same using (as-route)
open import CA37Q.Wide using (wide)
open import CA38P.Statements
open import CA38P.Route

module _ (F : Facts) (h : Help) (k : Nat) (p : Assignment) (s : Supply) where

  cheap-reply : (r : Request) (b t c fuel : Nat) → Cheap.ask h k p s r b t c fuel ≡ Names-and-exclusions.ask h k p s r b t c fuel
  cheap-reply r b t c fuel = trans (cong (λ q → Cheap.carry h k p s q b t c fuel) (quick-is F r b)) (Cheap.same-carry h k p s (select r b) t c fuel)

  wide-reply : (σ : Cheap-and-wide.Strategy) (r : Request) (b t c fuel : Nat) → Cheap-and-wide.ask-by k p s σ r b t c fuel ≡ Every-pair.ask h k p s r b t c fuel
  wide-reply σ r b t c fuel = trans (cong (λ q → Cheap-and-wide.carry k p s σ q b t c fuel) (wide-is F r b)) (Cheap-and-wide.same-carry h k p s σ (choose r b) t c fuel)

  -- So the promises hold, and enough fuel settles every request.
  kept : (σ : Cheap-and-wide.Strategy) (r : Request) (b t c fuel : Nat) → Every-pair.Promise h k p s r b t c (Cheap-and-wide.ask-by k p s σ r b t c fuel)
  kept σ r b t c fuel = subst (Every-pair.Promise h k p s r b t c) (sym (wide-reply σ r b t c fuel)) (Every-pair.kept h k p s r b t c fuel)

  settles : (σ : Cheap-and-wide.Strategy) (r : Request) (b t c fuel : Nat) → Enough s b t c fuel → Every-pair.Settled h k p s (Cheap-and-wide.ask-by k p s σ r b t c fuel)
  settles σ r b t c fuel e = subst (Every-pair.Settled h k p s) (sym (wide-reply σ r b t c fuel)) (Every-pair.settled h k p s r b t c fuel e)

-- No route means a proof that names and the request's own exclusions can't say it.
refusal-of : Facts → (r : Request) (b : Nat) → quick r b ≡ no-route → Refusal r b
refusal-of F r b e = by (select r b) (trans (sym (quick-is F r b)) e)
  where
  by : (q : Selected r b) → route-of q ≡ no-route → Refusal r b
  by (inl (by-names _ , _))           ()
  by (inl (by-guard _ _ _ _ _ _ , _)) ()
  by (inl (no-way _ , ()))            _
  by (inr n)                          _ = n
