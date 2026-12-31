{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37A: CA36Q's caller with the cheap selection. A route has no proofs in it. It's the route of
-- CA36A's `select`, so every reply is that of CA36Q, and a refusal still has its evidence.
module CA37A.Caller where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (exact; run)
open import CA15E.Assignments using (Assignment)
open import CA34A.Asked using (names-at)
open import CA35A.Settling using (settled)
open import CA35B.Language
open import CA35Q.Caller using (Reply; unsupported; reply) renaming (ask to ask-first)
open import CA36A.Caller using (Promise) renaming (ask to ask-ordinary)
open import CA36A.Select using (Refusal; Works; Selected; select)
open import CA36B.Guard using (Help; ask-guard)
import CA36Q.Caller as Landed
open import CA37A.Select

module _ (h : Help) (k : Nat) (p : Assignment) (s : Supply) where

  -- A route is about the request and x's bound. It can be used for many targets.
  carry : Route → (b t c fuel : Nat) → Reply
  carry (names l)     b t c fuel = reply (just (settled b t c fuel s k p l))
  carry (guard u v l) b t c fuel = reply (just (ask-guard h k fuel s b t c u v (names-at s b c l)))
  carry no-route      b t c fuel = unsupported

  ask : (r : Request) (b t c fuel : Nat) → Reply
  ask r b t c fuel = carry (quick r b) b t c fuel

  same-carry : {r : Request} {b : Nat} (q : Selected r b) (t c fuel : Nat) → carry (route-of q) b t c fuel ≡ Landed.carry h k p s q t c fuel
  same-carry (inl (by-names n , _))           t c fuel = refl
  same-carry (inl (by-guard u v _ n _ _ , _)) t c fuel = refl
  same-carry (inl (no-way _ , ()))
  same-carry (inr _)                          t c fuel = refl

  -- The reply of CA36Q, at every fuel
  same-reply : (r : Request) (b t c fuel : Nat) → ask r b t c fuel ≡ Landed.ask h k p s r b t c fuel
  same-reply r b t c fuel = trans (cong (λ q → carry q b t c fuel) (quick-is r b)) (same-carry (select r b) t c fuel)

  -- So it's that of the ordinary search on the selected route,
  same-ordinary : (r : Request) (b t c fuel : Nat) → ask r b t c fuel ≡ ask-ordinary k p s r b t c fuel
  same-ordinary r b t c fuel = trans (same-reply r b t c fuel) (Landed.same-reply h k p s r b t c fuel)

  -- the promises hold,
  kept : (r : Request) (b t c fuel : Nat) → Promise k p s r b t c (ask r b t c fuel)
  kept r b t c fuel = subst (Promise k p s r b t c) (sym (same-reply r b t c fuel)) (Landed.kept h k p s r b t c fuel)

  -- and what CA35Q supports gets its reply.
  as-before : (r : Request) (b t c fuel : Nat) → (ask-first k p s r b t c fuel ≡ unsupported → ⊥) → ask r b t c fuel ≡ ask-first k p s r b t c fuel
  as-before r b t c fuel n = trans (same-reply r b t c fuel) (Landed.as-before h k p s r b t c fuel n)

-- The evidence of a refusal. It isn't computed for a reply.
refusal-of : (r : Request) (b : Nat) → quick r b ≡ no-route → Refusal r b
refusal-of r b e = by (select r b) (trans (sym (quick-is r b)) e)
  where
  by : (q : Selected r b) → route-of q ≡ no-route → Refusal r b
  by (inl (by-names _ , _))           ()
  by (inl (by-guard _ _ _ _ _ _ , _)) ()
  by (inl (no-way _ , ()))            _
  by (inr n)                          _ = n
