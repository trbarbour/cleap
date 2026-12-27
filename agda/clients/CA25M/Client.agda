{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25M: a client that has the answers for one fuel and is granted the same amount
-- several times, for the generated `change`. Three ways to serve it, with the same replies.
module CA25M.Client where

open import Kics.Base
open import Kics.Bag using (sym; trans)
open import CA11H.Workload using (tied; result)
open import CA13D.General using (answer)
open import CA13D.Tied using (change-interval)
open import CA23M.Client using (Reply)
open import CA25M.Updates
open import CA25M.Right

repeated : Nat → Nat → List Nat
repeated zero    g = []
repeated (suc k) g = g ∷ repeated k g

module _ (t b c fuel g k : Nat) where

  -- The new answers alone; all answers by arithmetic, then those received are dropped; the same by search
  by-news by-prefix by-search : List Reply
  by-news   = follow 0 t b c (held 0 t b c fuel) fuel (repeated k g)
  by-prefix = again (answer 0 t b c) (held 0 t b c fuel) fuel (repeated k g)
  by-search = again (result tied t b c) (held 0 t b c fuel) fuel (repeated k g)

  news-search : by-news ≡ by-search
  news-search = change-follow t b c fuel (repeated k g)

  news-prefix : by-news ≡ by-prefix
  news-prefix = follow-right 0 t b c (answer 0 t b c) (λ f → trans (sym (change-interval t b c f)) (change-is t b c f)) fuel (repeated k g)
