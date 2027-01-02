{-# OPTIONS --safe --cubical-compatible #-}

module CA39K.Right where

open import Kics.Base
open import Kics.Runtime using (≤-refl)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Limits ; lowest ; highest)
open import CA31E.Resume using (meets)
open import CA31E.Splits using (_⊒_ ; ⊒-trans)
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA33F.Tail using (Known ; Asked)
open import CA37D.Turns using (Policy)
open import CA37H.Paced using (Force)
open import CA37S.Queues using (Queue)
open import CA37S.Published using (Inside ; cut-first ; cut-inside)
open import CA38L.Client using (module Carrying)
open import CA39K.Final renaming (finish to finish-once)

private variable
  j n : Nat

within : (ws : List (Queue n)) (k s : Limits) → k ⊒ finish-once ws k s
within ws k s with meets k
... | true = ≤-refl (lowest k) , ≤-refl (highest k)
... | false with ws
...   | [] = ≤-refl (lowest k) , ≤-refl (highest k)
...   | _ ∷ [] = cut-first k s
...   | _ ∷ _ ∷ _ = ≤-refl (lowest k) , ≤-refl (highest k)

safe : (ws : List (Queue n)) (k s : Limits) (u : Nat) → Inside k u → Inside s u → Inside (finish-once ws k s) u
safe ws k s u i h with meets k
... | true = i
... | false with ws
...   | [] = i
...   | _ ∷ [] = cut-inside k s u i h
...   | _ ∷ _ ∷ _ = i

module End (force : Force) (which : {m : Nat} → Choice m) (policy : Policy)
           (last : Known n → List (Asked n)) (as : Family (Block j) n)
           (steps : List Step) (period : Maybe Nat) where
  open Carrying force which policy last joint tuples as (each tuples as) steps period
  queues-now : Queued → List (Queue n)
  queues-now (queued s ws) = ws

  current : Carrying → Queued
  current x = fst (without-pace (its-run (without-it x)))

  final : Carrying → Limits
  final x = finish-once (queues-now (current x)) (published (without-it x)) (sum-limits (current x))

  no-wider : (x : Carrying) → published (without-it x) ⊒ final x
  no-wider x = within (queues-now (current x)) (published (without-it x)) (sum-limits (current x))

  -- No field of the carried state is replaced.
  result : Carrying → Carrying × Limits
  result x = x , final x

  same : (x : Carrying) → fst (result x) ≡ x
  same x = refl

  -- It suffices to have the two CA38L enclosures at the very same state.
  around : (x : Carrying) (u : Nat) → Inside (published (without-it x)) u →
           Inside (sum-limits (current x)) u → Inside (final x) u
  around x u = safe (queues-now (current x)) (published (without-it x)) (sum-limits (current x)) u

  retained : (x : Carrying) (earlier : Limits) → earlier ⊒ published (without-it x) → earlier ⊒ final x
  retained x earlier h = ⊒-trans earlier (published (without-it x)) (final x) h (no-wider x)
