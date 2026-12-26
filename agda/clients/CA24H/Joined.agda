{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24H: for every demand and every fuel the reply by arithmetic is the reference's.
module CA24H.Joined where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime using (answers; status)
open import CA23M.Client using (reply)
open import CA23N.Query using (result)
open import CA24H.Even
open import CA24H.Client
open import CA24H.Right

private
  replies : (d : Demand) (t b c m : Nat) {vs : List (Nat × Nat)} → vs ≡ some d (answers (result t b c m))
          → reply vs _ ≡ reply (some d (answers (result t b c m))) (status (result t b c m))
  replies d t b c m e = trans (cong (reply _) (sym (status-right t b c m))) (cong (λ us → reply us (status (result t b c m))) e)

opaque
  unfolding read-from

  reply-right : (d : Demand) (t b c m : Nat) → by-arithmetic d t b c m ≡ reference d t b c m
  reply-right first    t b c m = replies first t b c m (cong (some first) (sym (answers-right t b c m)))
  reply-right all      t b c m = replies all t b c m (sym (answers-right t b c m))
  reply-right two-ends t b c m = replies two-ends t b c m (outer-right t b c m)
