{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31B, CA30Q's desk with one more way to answer. Its indexed policy searches again
-- from the start if the status isn't known. Here the client settles from its own report. Each
-- reply, and so each page, is the ordinary search's, and that of all of CA30Q's policies.
module CA31B.Desk where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime hiding (run)
open import CA30Q.Desk
open import CA30Q.Exact using (reply-exact)
open import CA31B.Right using (path-settled)
open import CA31B.Settle using (settle-path)

settling-reply : Ask → Outcome (Nat × Nat)
settling-reply (ask q k m δ ρ) = settle-path k m (Posed.offer Q) [] (Posed.args Q) δ ρ
  where
  Q = pose q

settling-page : List Ask → List (Outcome (Nat × Nat))
settling-page []       = []
settling-page (a ∷ as) = settling-reply a ∷ settling-page as

settling-exact : (a : Ask) → settling-reply a ≡ reply ordinary a
settling-exact (ask q k m δ ρ) = path-settled k m (Posed.offer (pose q)) [] (Posed.args (pose q)) δ ρ

settling-same : (p : Policy) (a : Ask) → settling-reply a ≡ reply p a
settling-same p a = trans (settling-exact a) (sym (reply-exact p a))

page-same : (p : Policy) (as : List Ask) → settling-page as ≡ page p as
page-same p []       = refl
page-same p (a ∷ as) = both-same (settling-same p a) (page-same p as)
  where
  both-same : {o o′ : Outcome (Nat × Nat)} {os os′ : List (Outcome (Nat × Nat))} → o ≡ o′ → os ≡ os′ → o ∷ os ≡ o′ ∷ os′
  both-same refl refl = refl
