{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36Q: one caller with CA36A's selection and CA36B's solver for the guard. Names go to the client
-- that CA35Q uses. A guard, whichever exclusion is selected, goes to the pruned guarded search.
module CA36Q.Caller where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (exact; run)
open import CA15E.Assignments using (Assignment)
open import CA34A.Asked using (names-at)
open import CA35B.Language
open import CA35B.Run using (run)
open import CA35Q.Caller using (Reply; complete; incomplete; unsupported; reply; as-planned) renaming (carried-out to with-ordinary; ask to ask-first)
open import CA36A.Caller using (Promise) renaming (ask to ask-ordinary; carry to carry-ordinary; kept to kept-ordinary; as-before to ordinary-as-before)
open import CA36A.Select
open import CA36B.Guard using (Help; ask-guard)
open import CA36B.GuardRight using (guard-right)

------------------------------------------------------------------------
-- 1. What runs

-- `h` is who helps the guard, `k` the solver's budget and `p` the path that the client for names tries.
module _ (h : Help) (k : Nat) (p : Assignment) (s : Supply) where

  carried-out : {r : Request} {b : Nat} → Plan r b → (t c fuel : Nat) → Maybe (Outcome (Nat × Nat))
  carried-out         q@(by-names _)         t c fuel = with-ordinary k p s q t c fuel
  carried-out {b = b} (by-guard u v _ n _ _) t c fuel = just (ask-guard h k fuel s b t c u v (names-at s b c (list n)))
  carried-out         (no-way _)             t c fuel = nothing

  -- A selection is about the request and x's bound. It can be used for many targets.
  carry : {r : Request} {b : Nat} → Selected r b → (t c fuel : Nat) → Reply
  carry (inl (q , _)) t c fuel = reply (carried-out q t c fuel)
  carry (inr _)       t c fuel = unsupported

  ask : (r : Request) (b t c fuel : Nat) → Reply
  ask r b t c fuel = carry (select r b) t c fuel

  ----------------------------------------------------------------------
  -- 2. Every reply is that of the selected route with the ordinary search, also with little fuel.

  same-outcome : {r : Request} {b : Nat} (q : Plan r b) (t c fuel : Nat) → carried-out q t c fuel ≡ run s q t c fuel
  same-outcome         q@(by-names _)         t c fuel = as-planned k p s q t c fuel
  same-outcome {b = b} (by-guard u v _ n _ _) t c fuel = cong just (guard-right h k fuel s b t c u v (names-at s b c (list n)))
  same-outcome         (no-way _)             t c fuel = refl

  same-carry : {r : Request} {b : Nat} (q : Selected r b) (t c fuel : Nat) → carry q t c fuel ≡ carry-ordinary k p s q t c fuel
  same-carry (inl (q , _)) t c fuel = cong reply (trans (same-outcome q t c fuel) (sym (as-planned k p s q t c fuel)))
  same-carry (inr _)       t c fuel = refl

  same-reply : (r : Request) (b t c fuel : Nat) → ask r b t c fuel ≡ ask-ordinary k p s r b t c fuel
  same-reply r b t c fuel = same-carry (select r b) t c fuel

  -- So the promises hold,
  kept : (r : Request) (b t c fuel : Nat) → Promise k p s r b t c (ask r b t c fuel)
  kept r b t c fuel = subst (Promise k p s r b t c) (sym (same-reply r b t c fuel)) (kept-ordinary k p s r b t c fuel)

  -- and what CA35Q's caller supports gets its reply.
  as-before : (r : Request) (b t c fuel : Nat) → (ask-first k p s r b t c fuel ≡ unsupported → ⊥) → ask r b t c fuel ≡ ask-first k p s r b t c fuel
  as-before r b t c fuel h = trans (same-reply r b t c fuel) (ordinary-as-before k p s r b t c fuel h)
