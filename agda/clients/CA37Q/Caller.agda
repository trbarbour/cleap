{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37Q: one caller with CA37A's cheap selection, CA37B's wider class and a rule that picks the search
-- before it runs. No strategy changes a reply. So the rule needs no proof, only measurements.
module CA37Q.Caller where

open import Agda.Builtin.Nat using (_<_)
open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (exact; run; sound)
open import CA15E.Assignments using (Assignment)
open import CA34A.Asked using (names-at) renaming (Said to Answers)
open import CA34A.Bundle using (tree-at)
open import CA35A.Settling using (settled)
open import CA35B.Guarded using (except-at)
open import CA35B.Language
open import CA35Q.Caller using (Reply; unsupported; say; reply; as-planned)
open import CA36A.Select using (names-work; guard-works)
open import CA36A.Wider using (single-guard)
open import CA36B.Guard using (Help; when-decided; ask-guard)
open import CA36B.GuardRight using (guard-right)
import CA36Q.Caller as Earlier
open import CA37A.Select using (Route; names; guard; no-route)
open import CA37B.Choose using (selected; beside; beyond; choose) renaming (Route to Proved)
import CA37B.Caller as Landed
open import CA37B.Rows using (Enough)
open import CA37Q.Same using (as-route; wide-is)
open import CA37Q.Wide

------------------------------------------------------------------------
-- 1. What runs

data Strategy : Set where
  ordinary : Strategy               -- the plain search
  solving  : Help → Strategy        -- with the solver: for the target alone, or with the exclusion too

-- The rule looks at z's bound only. The ordinary search goes through all z, and the solver computes it.
-- The number is from measurements (report, section 4).
long : Nat
long = 16

chosen : (c : Nat) → Strategy
chosen c = by (long < suc c)
  where
  by : Bool → Strategy
  by true  = solving when-decided
  by false = ordinary

module _ (k : Nat) (p : Assignment) (s : Supply) where

  carry : Strategy → Route → (b t c fuel : Nat) → Reply
  carry ordinary    (names l)     b t c fuel = say (search fuel (names-at s b c l) (tree-at s b t c))
  carry (solving _) (names l)     b t c fuel = say (settled b t c fuel s k p l)
  carry ordinary    (guard u v l) b t c fuel = say (search fuel (names-at s b c l) (except-at s b t c u v))
  carry (solving h) (guard u v l) b t c fuel = say (ask-guard h k fuel s b t c u v (names-at s b c l))
  carry _           no-route      b t c fuel = unsupported

  -- A route is about the request and x's bound, and the rule about z's bound. Both can be used for many targets.
  ask-by : Strategy → (r : Request) (b t c fuel : Nat) → Reply
  ask-by q r b t c fuel = carry q (wide r b) b t c fuel

  ask : (r : Request) (b t c fuel : Nat) → Reply
  ask r b t c fuel = ask-by (chosen c) r b t c fuel

------------------------------------------------------------------------
-- 2. Every strategy has the reply of CA37B's caller, at every fuel, whatever helps there.

module _ (h : Help) (k : Nat) (p : Assignment) (s : Supply) where

  private
    with-guard : (σ : Strategy) (b t c fuel u v : Nat) (l : Answers) → carry k p s σ (guard u v l) b t c fuel ≡ say (ask-guard h k fuel s b t c u v (names-at s b c l))
    with-guard ordinary     b t c fuel u v l = sym (cong say (guard-right h k fuel s b t c u v (names-at s b c l)))
    with-guard (solving h′) b t c fuel u v l = cong say (trans (guard-right h′ k fuel s b t c u v (names-at s b c l)) (sym (guard-right h k fuel s b t c u v (names-at s b c l))))

  same-carry : {r : Request} {b : Nat} (σ : Strategy) (q : Proved r b) (t c fuel : Nat) → carry k p s σ (as-route q) b t c fuel ≡ Landed.carry h k p s q t c fuel
  same-carry ordinary     (selected (q , names-work n)) t c fuel = sym (cong reply (as-planned k p s q t c fuel))
  same-carry (solving _)  (selected (_ , names-work n)) t c fuel = refl
  same-carry {b = b} σ    (selected (_ , guard-works u v l n _ _)) t c fuel = with-guard σ b t c fuel u v (list n)
  same-carry {b = b} σ    (beside (single-guard u v _ _ n)) t c fuel = with-guard σ b t c fuel u v (list n)
  same-carry ordinary     (beyond _) t c fuel = refl
  same-carry (solving _)  (beyond _) t c fuel = refl

  same-reply : (σ : Strategy) (r : Request) (b t c fuel : Nat) → ask-by k p s σ r b t c fuel ≡ Landed.ask h k p s r b t c fuel
  same-reply σ r b t c fuel = trans (cong (λ q → carry k p s σ q b t c fuel) (wide-is r b)) (same-carry σ (choose r b) t c fuel)

  -- So the promises hold: the wanted rows, or a proof that no one guard says the request.
  kept : (σ : Strategy) (r : Request) (b t c fuel : Nat) → Landed.Promise h k p s r b t c (ask-by k p s σ r b t c fuel)
  kept σ r b t c fuel = subst (Landed.Promise h k p s r b t c) (sym (same-reply σ r b t c fuel)) (Landed.kept h k p s r b t c fuel)

  settles : (σ : Strategy) (r : Request) (b t c fuel : Nat) → Enough s b t c fuel → Landed.Settled h k p s (ask-by k p s σ r b t c fuel)
  settles σ r b t c fuel e = subst (Landed.Settled h k p s) (sym (same-reply σ r b t c fuel)) (Landed.settled h k p s r b t c fuel e)

  -- What CA36Q supports has its reply.
  as-before : (σ : Strategy) (r : Request) (b t c fuel : Nat) → (Earlier.ask h k p s r b t c fuel ≡ unsupported → ⊥) → ask-by k p s σ r b t c fuel ≡ Earlier.ask h k p s r b t c fuel
  as-before σ r b t c fuel n = trans (same-reply σ r b t c fuel) (Landed.as-before h k p s r b t c fuel n)

-- In particular, no strategy differs from another one.
no-difference : (k : Nat) (p : Assignment) (s : Supply) (σ τ : Strategy) (r : Request) (b t c fuel : Nat) → ask-by k p s σ r b t c fuel ≡ ask-by k p s τ r b t c fuel
no-difference k p s σ τ r b t c fuel = trans (same-reply when-decided k p s σ r b t c fuel) (sym (same-reply when-decided k p s τ r b t c fuel))
