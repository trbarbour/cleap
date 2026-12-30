{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36A: CA35Q's caller with the selected plan. The replies are CA35Q's. "Unsupported" now promises
-- that no exclusion of the request can be the one guard, and it's another reply than "complete" with no
-- rows.
module CA36A.Caller where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (exact; run)
open import CA15E.Assignments using (Assignment)
open import CA35B.Language
open import CA35B.Rows using (_⊑_; Of; part; all; wanted)
open import CA35B.Run using (run; run-right)
open import CA35Q.Caller using (Reply; complete; incomplete; unsupported; say; reply; carried-out; as-planned) renaming (ask to ask-first)
open import CA36A.Select

module _ (k : Nat) (p : Assignment) (s : Supply) where

  carry : {r : Request} {b : Nat} → Selected r b → (t c fuel : Nat) → Reply
  carry (inl (q , _)) t c fuel = reply (carried-out k p s q t c fuel)
  carry (inr _)       t c fuel = unsupported

  ask : (r : Request) (b t c fuel : Nat) → Reply
  ask r b t c fuel = carry (select r b) t c fuel

  Promise : (r : Request) (b t c : Nat) → Reply → Set
  Promise r b t c (complete rows)   = rows ≡ wanted (meant r) b t c
  Promise r b t c (incomplete rows) = rows ⊑ wanted (meant r) b t c
  Promise r b t c unsupported       = Refusal r b

  -- At every fuel, supply, budget and path
  kept : (r : Request) (b t c fuel : Nat) → Promise r b t c (ask r b t c fuel)
  kept r b t c fuel = by (select r b)
    where
    said : (o : Outcome (Nat × Nat)) → Of (wanted (meant r) b t c) o → Promise r b t c (say o)
    said (outcome rows exhausted) h = all h tt
    said (outcome rows cut)       h = part h
    by : (q : Selected r b) → Promise r b t c (carry q t c fuel)
    by (inr n)                                 = n
    by (inl (q , names-work n))                = subst (λ o → Promise r b t c (reply o)) (sym (as-planned k p s q t c fuel)) (said _ (run-right s q t c fuel))
    by (inl (q , guard-works u v l n h un))    = subst (λ o → Promise r b t c (reply o)) (sym (as-planned k p s q t c fuel)) (said _ (run-right s q t c fuel))

  -- Every request that CA35Q's caller supports gets the same reply here.
  as-before : (r : Request) (b t c fuel : Nat) → (ask-first k p s r b t c fuel ≡ unsupported → ⊥) → ask r b t c fuel ≡ ask-first k p s r b t c fuel
  as-before r b t c fuel h = by (plan r b) h
    where
    by : (q : Plan r b) → (reply (carried-out k p s q t c fuel) ≡ unsupported → ⊥) → carry (from-plan r b q) t c fuel ≡ reply (carried-out k p s q t c fuel)
    by (by-names n)           h = refl
    by (by-guard u v l n e un) h = refl
    by (no-way un)            h = ⊥-elim (h refl)
