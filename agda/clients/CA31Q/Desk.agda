{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31Q, CA30Q's desk with the joined client. Each reply, and so each page, is that of
-- all of CA30Q's policies, for every number of probes.
module CA31Q.Desk where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime hiding (run)
open import CA30C.Path using (bits; follow)
open import CA30Q.Desk
open import CA30Q.Exact using (reply-exact)
open import CA31Q.Join using (ask-joined)
open import CA31Q.Right using (ask-joined-right)

module _ (n r : Nat) where

  joined-reply : Ask → Outcome (Nat × Nat)
  joined-reply (ask q k m δ ρ) = ask-joined k m n r (follow (bits ρ)) (Posed.offer Q) [] (Posed.args Q) δ
    where
    Q = pose q

  joined-page : List Ask → List (Outcome (Nat × Nat))
  joined-page []       = []
  joined-page (a ∷ as) = joined-reply a ∷ joined-page as

  joined-same : (p : Policy) (a : Ask) → joined-reply a ≡ reply p a
  joined-same p a@(ask q k m δ ρ) = trans (ask-joined-right k m n r (follow (bits ρ)) (Posed.offer (pose q)) [] (Posed.args (pose q)) δ) (sym (reply-exact p a))

  page-same : (p : Policy) (as : List Ask) → joined-page as ≡ page p as
  page-same p []       = refl
  page-same p (a ∷ as) = both-same (joined-same p a) (page-same p as)
    where
    both-same : {o o′ : Outcome (Nat × Nat)} {os os′ : List (Outcome (Nat × Nat))} → o ≡ o′ → os ≡ os′ → o ∷ os ≡ o′ ∷ os′
    both-same refl refl = refl
