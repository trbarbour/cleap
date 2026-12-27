{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28B, what runs: for a query with its arguments and its fuel, the first solver budget
-- at which the quick reply doesn't know the status any more. The client is any of the three
-- lists of keys for the solver, with any evidence. CA19F's own client is `draws` with
-- `all-draws`, and CA25A's clients are the two others.
module CA28B.Use where

open import Kics.Base
open import Kics.Runtime hiding (run; Verdict)
open import CA15E.Prune using (Report)
open import CA18B.Hints using (size)
open import CA18B.Numbers using (greater)
open import CA19F.Program using (Point; keys-of)
open import CA19F.Package using (Route; hints-for; plain)
open import CA20F.Judge using (Verdict; it-is; unknown; Priced)
open import CA20F.Support using (support)
open import CA20F.Use using (Evidence; priced; report-with)
open import CA22L.Judge using (judge-once)
open import CA25A.Use using (safe-keys)
open import CA28B.Limit using (longest-announced; quick-limit)
open import CA28B.Search public using (Loss; never; from; scan; halve; First)

private
  -- Only application in a proof. The compiled program makes the argument once (CA20H).
  once : {A B : Set} → (A → B) → A → B
  once f x = f x

-- The solver's keys: of all draws, of the sum, and of the sum behind the first of all draws
data Keys : Set where
  draws the-sum with-first : Keys

keys : Keys → Point → List ID
keys draws      P = keys-of P
keys the-sum    P = support P
keys with-first P = safe-keys P

is-known : Verdict → Bool
is-known (it-is _)   = true
is-known (unknown _) = false

-- Does the reply with this budget tell the status?
knows-with : (m t : Nat) (P : Point) (js : Priced) (ks : List ID) → Nat → Bool
knows-with m t P js ks k = is-known (judge-once js m (report-with k m ks t P))

-- Two limits, and two searches. The lists are made once for all budgets.
data Way : Set where
  one-by-one halving halving-exactly : Way

private
  seek : Way → (m t : Nat) (P : Point) (js : Priced) (ks : List ID) → Loss
  seek one-by-one      m t P js ks = scan (knows-with m t P js ks) (quick-limit P)
  seek halving         m t P js ks = halve (knows-with m t P js ks) (quick-limit P)
  seek halving-exactly m t P js ks = halve (knows-with m t P js ks) (longest-announced ks m t P)

-- Without a package there is no solver, and the status is always known.
first-loss : Way → Keys → Evidence → (m : Nat) → Route → Loss
first-loss w c v m (hints-for t P) = once (λ js → once (seek w m t P js) (keys c P)) (priced v P)
first-loss w c v m plain           = never
