{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38B: the search with two guards after any decisions. It's CA35B's loops with two branches taken away.
module CA38B.Searched where

open import Kics.Base
open import Kics.Bag using (trans; cong)
open import Kics.Runtime
open import Kics.Examples
open import Search.Programs using (numᴸ)
open import CA10F.Closed using (single)
open import CA33B.Draws using (rest)
open import CA34A.Bundle using (x-at; y-at; z-at)
open import CA34A.Settled
open import CA35B.Except
open import CA35B.Guarded using (branches; if-apart)
open import CA38B.Hidden
open import CA38B.Two

-- The row (x + y , z), unless (x , y) is one of the two pairs
unless-two : (u v u′ v′ x y z : Nat) → Outcome (Nat × Nat)
unless-two u v u′ v′ x y z = if-apart (apart x u + apart y v) (if-apart (apart x u′ + apart y v′) (single (x + y , z)))

two-searched : (s : Supply) (b t c u v u′ v′ fuel : Nat) (δ : Decisions)
             → search fuel δ (two-at s b t c u v u′ v′) ≡ branches t (rest δ (x-at s) b) (rest δ (y-at s)) (rest δ (z-at s) c) fuel (unless-two u v u′ v′)
two-searched s b t c u v u′ v′ fuel δ = any-behind s b t c (left r) (left (left (right r))) (left q) (left (left (right q))) (left (left n)) (left (left (right (right q)))) (left (left (right (right n))))
    (behind-both s b c u v u′ v′) (unless-two u v u′ v′) behind fuel δ
  where
  r q n : Supply
  r = right (right (right s))
  q = left (right (right (left (right r))))
  n = left (right (right (left (right q))))
  far : (n : Supply) (u v x y : Nat) (δ : Decisions) → Settles δ (X s b c) x → Settles δ (Y s b c) y → Settles δ (distance s b c n u v) (apart x u + apart y v)
  far n u v x y δ hx hy = settled-sum δ (both-place n) _ _ _ _ (settled-apart δ (x-place n) _ _ x u hx (settled-num δ u)) (settled-apart δ (y-place n) _ _ y v hy (settled-num δ v))
  behind : (x y z f : Nat) (δ : Decisions) → Settles δ (X s b c) x → Settles δ (Y s b c) y → Settles δ (Z s b c) z → search f δ (observePair (behind-both s b c u v u′ v′)) ≡ unless-two u v u′ v′ x y z
  behind x y z f δ hx hy hz =
    trans (guarded (guard-place (first-place s)) _ f δ _ _ (far (first-place s) u v x y δ hx hy)) (cong (if-apart (apart x u + apart y v))
    (trans (guarded (guard-place (second-place s)) _ f δ _ _ (far (second-place s) u′ v′ x y δ hx hy)) (cong (if-apart (apart x u′ + apart y v′))
    (trans (known _ _ (x + y) f δ (settled-sum δ (pair-place s) _ _ x y hx hy)) (known _ _ z f δ hz)))))
