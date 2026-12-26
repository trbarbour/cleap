{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25B, closed cases. The two verdicts of a line are always of one report.
module CA25B.Controls where

open import Kics.Base
open import Kics.Runtime hiding (run; Verdict)
open import CA15E.Prune using (Report; Skip; skipped; walked)
open import CA18B.Hints using (size; items)
open import CA19F.Program using (Point; keys-of)
open import CA20F.Controls using (four; two; wider-at; carried-at; weighed-at)
open import CA20F.Judge using (Verdict; it-is; unknown; no-evidence; too-little-fuel; judge)
open import CA20F.Queries using (carried-offer)
open import CA20F.Support using (support; read)
open import CA20F.Use using (Evidence; none; all-draws; the-sum's; report-on; ask-quick; ask)
open import CA19F.Package using (tree)
open import CA19F.Queries using (wider-offer)
open import CA22L.Cost using (price)
open import CA25B.Right

-- By the keys of all draws, and by the sum's
pair-of : {n : Nat} → Point → Report n (Nat × Nat) → Verdict × Verdict
pair-of P R = judge (just (keys-of P)) R , judge (just (support P)) R

on-one : (budget fuel target : Nat) → Point → Verdict × Verdict
on-one k m t P = pair-of P (report-on k m t P)

-- For each skipped subtree: the fuel there, the open keys of all draws, and those of the sum
prices : (budget fuel target : Nat) → Point → List (Nat × Nat × Nat)
prices k m t P = each (skipped (report-on k m t P))
  where
  each : {n : Nat} → List (Skip n (Nat × Nat)) → List (Nat × Nat × Nat)
  each []       = []
  each (u ∷ us) = (Skip.fuel u , price (keys-of P) (Skip.decisions u) , price (support P) (Skip.decisions u)) ∷ each us

------------------------------------------------------------------------
-- 1. Better: an unused draw has three keys more. Four coins, two of the other, fuel 6.

improves : on-one 99 6 9 (wider-at 9 3 4 2) ≡ (unknown too-little-fuel , it-is exhausted)
improves = refl

-- All of it is skipped at once, so no key is decided there.
improves-by : prices 99 6 9 (wider-at 9 3 4 2) ≡ (6 , 9 , 6) ∷ []
improves-by = refl

-- With decided keys: each decision takes one from the fuel, and one from both prices.
decided-keys : (on-one 99 4 3 (wider-at 3 1 2 1) ≡ (it-is exhausted , it-is exhausted)) × (on-one 99 3 3 (wider-at 3 1 2 1) ≡ (unknown too-little-fuel , it-is exhausted))
decided-keys = refl , refl

decided-by : prices 99 3 3 (wider-at 3 1 2 1) ≡ (2 , 3 , 2) ∷ (0 , 1 , 0) ∷ (1 , 2 , 1) ∷ []
decided-by = refl

------------------------------------------------------------------------
-- 2. As good: known by both, or unknown for the same reason

both-unknown : on-one 99 5 9 (wider-at 9 3 4 2) ≡ (unknown too-little-fuel , unknown too-little-fuel)
both-unknown = refl

both-know : on-one 99 9 9 (wider-at 9 3 4 2) ≡ (it-is exhausted , it-is exhausted)
both-know = refl

-- No draw is unused, so the lists have the same keys.
nothing-unused : on-one 99 5 9 (wider-at 9 0 4 2) ≡ (unknown too-little-fuel , unknown too-little-fuel)
nothing-unused = refl

-- Another reason only with no evidence at all
no-evidence-at-all : judge nothing (report-on 99 5 9 (wider-at 9 3 4 2)) ≡ unknown no-evidence
no-evidence-at-all = refl

------------------------------------------------------------------------
-- 3. A draw for the answer only, behind a guard that is reached. `carried` pays 2 with 2,
-- and then opens `w`, for which there is no fuel. The walk finds that, and no evidence is
-- asked. So both say cut, though the sum's three keys have fuel.

still-cut : on-one 99 3 2 (carried-at 2 3 2 1) ≡ (it-is cut , it-is cut)
still-cut = refl

still-cut-settled : ask 99 3 the-sum's carried-offer [] (four 2 3 2 1) ≡ search 3 [] (tree carried-offer [] (four 2 3 2 1))
still-cut-settled = refl

-- Behind a guard that isn't reached the same draw costs nothing.
not-reached : on-one 99 2 9 (carried-at 9 3 2 0) ≡ (unknown too-little-fuel , it-is exhausted)
not-reached = refl

------------------------------------------------------------------------
-- 4. Repeated keys. In CA19F's `weighed-in` the sum meets 28 keys, and 4 are different.
-- Each list must have a key once. With the list as it is met the sum's evidence would tell
-- less than all draws.

repeated : on-one 99 4 11 (weighed-at 4 11) ≡ (it-is exhausted , it-is exhausted)
repeated = refl

met : Point → List ID
met P = read (Point.numbers P) (items (Point.sum P))

as-met-is-worse : judge (just (met (weighed-at 4 11))) (report-on 99 4 11 (weighed-at 4 11)) ≡ unknown too-little-fuel
as-met-is-worse = refl

------------------------------------------------------------------------
-- 5. The theorem at closed cases

by-theorem : judge (just (support (carried-at 2 3 2 1))) (report-on 99 3 2 (carried-at 2 3 2 1)) ≡ it-is cut
by-theorem = keeps-status (sum's-better (carried-at 2 3 2 1) (report-on 99 3 2 (carried-at 2 3 2 1))) cut refl

reason-by-theorem : snd (ask-quick 99 5 all-draws wider-offer [] (four 9 3 4 2)) ≡ unknown too-little-fuel
reason-by-theorem = keeps-reason (better 99 5 wider-offer [] (four 9 3 4 2)) too-little-fuel refl
