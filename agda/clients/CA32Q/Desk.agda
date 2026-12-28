{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32Q, CA30Q's desk with the capped client. Each reply, and so each page, is that of
-- all of CA30Q's policies, for every number of probes and every credit.
module CA32Q.Desk where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime hiding (run)
open import CA30C.Path using (bits; follow)
open import CA30Q.Desk
open import CA30Q.Exact using (reply-exact)
open import CA32Q.Join using (ask-capped)
open import CA32Q.Right using (ask-capped-right)

module _ (n c : Nat) where

  capped-reply : Ask → Outcome (Nat × Nat)
  capped-reply (ask q k m δ ρ) = ask-capped k m n c (follow (bits ρ)) (Posed.offer Q) [] (Posed.args Q) δ
    where
    Q = pose q

  capped-page : List Ask → List (Outcome (Nat × Nat))
  capped-page []       = []
  capped-page (a ∷ as) = capped-reply a ∷ capped-page as

  capped-same : (p : Policy) (a : Ask) → capped-reply a ≡ reply p a
  capped-same p a@(ask q k m δ ρ) = trans (ask-capped-right k m n c (follow (bits ρ)) (Posed.offer (pose q)) [] (Posed.args (pose q)) δ) (sym (reply-exact p a))

  page-same : (p : Policy) (as : List Ask) → capped-page as ≡ page p as
  page-same p []       = refl
  page-same p (a ∷ as) = both-same (capped-same p a) (page-same p as)
    where
    both-same : {o o′ : Outcome (Nat × Nat)} {os os′ : List (Outcome (Nat × Nat))} → o ≡ o′ → os ≡ os′ → o ∷ os ≡ o′ ∷ os′
    both-same refl refl = refl
