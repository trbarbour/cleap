{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA17B, a control: a raise that only counts its transitions, and opens all choices
-- in the last one. It gives the same rounds after the same number of transitions, so no
-- result shows the fault. `ca17b/run.py` counts what each transition looks at, and
-- `test/refused/CA17B/LooksAhead` is what Agda says about it.
module CA17B.Late where

open import Kics.Base
open import CA14G.Machine using (Waiting; module Keep)
open import CA17B.Machine

data Waits (A : Set) : Set where
  late : Nat → List A → Nat → List (Waiting A) → Waits A
  ready′ : State A → Waits A

begin : {A : Set} → Nat → List A → Nat → List (Waiting A) → Waits A
begin g vs m ws = late g vs m ws

next : {A : Set} → Waits A → Waits A
next (late g vs (suc m) ws) = late g vs m ws
next (late g vs zero    ws) = ready′ (searching vs (Keep.opened g ws []) [])
next (ready′ σ)             = ready′ (step σ)

nexts : {A : Set} → Nat → Waits A → Waits A
nexts zero    x = x
nexts (suc q) x = nexts q (next x)

phase′ : {A : Set} → Waits A → Phase
phase′ (late _ _ _ _) = preparing
phase′ (ready′ σ)     = phase σ
