{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35Q: one function for a user. It takes a request in CA35B's language and says what it has:
-- all rows, some rows, or that the request isn't supported. Names in the source's words go to CA35A's
-- settled client. A guard goes to the same client, with the offer for the guarded query.
module CA35Q.Caller where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (exact; run)
open import CA15E.Assignments using (Assignment)
open import CA19F.HandOver
open import CA19F.Package using (tree)
open import CA19F.Queries using (bundle-offer)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (∅; _▸_; nat)
open import Search.Programs using (numᴸ)
import CA31B.Right as Settled
open import CA31B.Settle using (settle-tried)
open import CA34A.Asked using (names-at; expected; mapped)
open import CA34A.Bundle using (tree-at)
open import CA35A.Settling using (settled; settled-right; Has-package)
open import CA35B.Except using (except; R-except)
open import CA35B.Guarded using (except-at)
open import CA35B.Language
open import CA35B.Rows using (_⊑_; Of; part; all; wanted)
open import CA35B.Run using (run; run-right; ends; interpret; Ended)

------------------------------------------------------------------------
-- 1. The guarded query, offered to the client like any other

unquoteDecl except-offer = hand-over R-except (quote except) except-offer

numbers : (b t c u v : Nat) → Envᴸ (∅ ▸ nat ▸ nat ▸ nat ▸ nat ▸ nat)
numbers b t c u v = ((((tt , numᴸ b) , numᴸ t) , numᴸ c) , numᴸ u) , numᴸ v

offered : (s : Supply) (b t c u v : Nat) → tree except-offer s (numbers b t c u v) ≡ except-at s b t c u v
offered s b t c u v = refl

-- The producer has a package for `bundle`, but none for the guarded query: it wants a pair of sums right
-- behind the test, and the guard is there. So the solver helps with names only, and a guard gets the
-- ordinary search, through the same client.
two-routes : Has-package bundle-offer × (Has-package except-offer → ⊥)
two-routes = tt , λ h → h

------------------------------------------------------------------------
-- 2. A plan, run by the settled client. `k` is the solver's budget and `p` the path that it tries.

module _ (k : Nat) (p : Assignment) (s : Supply) where

  carried-out : {r : Request} {b : Nat} → Plan r b → (t c fuel : Nat) → Maybe (Outcome (Nat × Nat))
  carried-out {b = b} (by-names n)           t c fuel = just (settled b t c fuel s k p (list n))
  carried-out {b = b} (by-guard u v _ n _ _) t c fuel = just (settle-tried k fuel except-offer s (numbers b t c u v) (names-at s b c (list n)) p)
  carried-out         (no-way _)             t c fuel = nothing

  -- The client gives what CA35B's plain searches give, with the status.
  as-planned : {r : Request} {b : Nat} (q : Plan r b) (t c fuel : Nat) → carried-out q t c fuel ≡ run s q t c fuel
  as-planned {b = b} (by-names n) t c fuel = cong just (trans (settled-right b t c fuel s k p (list n)) (sym (mapped (list n) b t c fuel s)))
  as-planned {b = b} (by-guard u v _ n _ _) t c fuel = cong just (Settled.tried-settled k fuel except-offer s (numbers b t c u v) (names-at s b c (list n)) p)
  as-planned (no-way _) t c fuel = refl

------------------------------------------------------------------------
-- 3. The reply

data Reply : Set where
  complete    : List (Nat × Nat) → Reply      -- these are all rows
  incomplete  : List (Nat × Nat) → Reply      -- some of them, the fuel is used up
  unsupported : Reply

say : Outcome (Nat × Nat) → Reply
say (outcome rows exhausted) = complete rows
say (outcome rows cut)       = incomplete rows

reply : Maybe (Outcome (Nat × Nat)) → Reply
reply (just o) = say o
reply nothing  = unsupported

-- For a user: the request, the bounds, the target and the fuel. The rest is fixed.
ask : (k : Nat) (p : Assignment) (s : Supply) (r : Request) (b t c fuel : Nat) → Reply
ask k p s r b t c fuel = reply (carried-out k p s (plan r b) t c fuel)

-- What each reply promises
Promise : (r : Request) (b t c : Nat) → Reply → Set
Promise r b t c (complete rows)   = rows ≡ wanted (meant r) b t c
Promise r b t c (incomplete rows) = rows ⊑ wanted (meant r) b t c
Promise r b t c unsupported       = No-names (meant r) b

private
  as-asked : (k : Nat) (p : Assignment) (s : Supply) (r : Request) (b t c fuel : Nat) → ask k p s r b t c fuel ≡ reply (interpret s r b t c fuel)
  as-asked k p s r b t c fuel = cong reply (as-planned k p s (plan r b) t c fuel)

-- It's kept at every fuel, supply, budget and path.
kept : (k : Nat) (p : Assignment) (s : Supply) (r : Request) (b t c fuel : Nat) → Promise r b t c (ask k p s r b t c fuel)
kept k p s r b t c fuel = subst (Promise r b t c) (sym (as-asked k p s r b t c fuel)) (by (plan r b))
  where
  said : (o : Outcome (Nat × Nat)) → Of (wanted (meant r) b t c) o → Promise r b t c (say o)
  said (outcome rows exhausted) h = all h tt
  said (outcome rows cut)       h = part h
  by : (q : Plan r b) → Promise r b t c (reply (run s q t c fuel))
  by q@(by-names _)           = said _ (run-right s q t c fuel)
  by q@(by-guard _ _ _ _ _ _) = said _ (run-right s q t c fuel)
  by (no-way un)              = un

-- With b + b + c units of fuel nothing is incomplete.
Final : Reply → Set
Final (incomplete _) = ⊥
Final _              = ⊤

enough : (k : Nat) (p : Assignment) (s : Supply) (r : Request) (b t c fuel : Nat) → (b + (b + (c + 0))) ≤ fuel → Final (ask k p s r b t c fuel)
enough k p s r b t c fuel h = subst Final (sym (as-asked k p s r b t c fuel)) (by (interpret s r b t c fuel) (ends s r b t c fuel h))
  where
  by : (o : Maybe (Outcome (Nat × Nat))) → Ended o → Final (reply o)
  by nothing                      e = tt
  by (just (outcome _ exhausted)) e = tt
  by (just (outcome _ cut))       e = e

-- The solver's budget and the path change nothing in it.
same-reply : (k k′ : Nat) (p p′ : Assignment) (s : Supply) (r : Request) (b t c fuel : Nat) → ask k p s r b t c fuel ≡ ask k′ p′ s r b t c fuel
same-reply k k′ p p′ s r b t c fuel = trans (as-asked k p s r b t c fuel) (sym (as-asked k′ p′ s r b t c fuel))
