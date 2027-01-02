{-# OPTIONS --safe --cubical-compatible #-}

module CA39H.Right where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Runtime using (_≤_)
open import Kics.Bag using (cong ; trans ; sym ; subst)
open import CA13D.Arithmetic using (_≤ᵇ_ ; tested)
open import CA13H.Language using (Val)
open import CA15C.Finite using (size)
open import CA27F.Exact using (Lists)
open import CA27F.Union using (Block)
open import CA29D.Forest using (Family)
open import CA29D.OfBlocks using (Some)
open import CA37G.Packed using (meet-blocks ; started ; turn ; State ; low ; high ; paid)
import CA37G.Packed as B
open import CA37G.OfBlocks using (around)
open import CA39H.Plan
open import CA39H.Compare using (module Comparison)

restore : (k t : Nat) → suc k ≤ t → k + (t - k) ≡ t
restore zero t h = refl
restore (suc k) (suc t) h = cong suc (restore k t h)

same-credit : (w : Pattern) (f k t : Nat) → credit (build w f k t) ≡ t
same-credit w zero k t = refl
same-credit w (suc f) k t with t ≤ᵇ k | tested t k
... | true | _ = refl
... | false | h = trans (cong (k +_) (same-credit w f (next-size w k) (t - k))) (restore k t h)

module _ {j n : Nat} (as : Family (Block j) n) (us : List (Val j)) (U : Lists (Some as) us)
         (l h : Nat) (lb : l ≤ size us) (ub : size us ≤ h) where
  open Comparison (meet-blocks {j})
  open Watch (meet-blocks {j})
  private
    S = started l h as
    agree : (gs : List Nat) (s : State {j}) → turns gs s ≡ B.turns gs s
    agree [] s = refl
    agree (g ∷ gs) s = agree gs (turn g s)
    safe = around as us U l h lb ub

  better : (p : Plan) → Better (fst (observe p S)) (turn (credit p) S)
  better p = no-wider (fst (observe p S)) (turn (credit p) S) (size us) (watching p S)
    (subst (λ T → Inside T (size us)) (sym (trans (observed p S) (agree (grants p) S))) (safe (grants p)))
    (safe (credit p ∷ []))

  at-credit : (w : Pattern) (a t : Nat) → Better (fst (observe (schedule w a t) S)) (turn t S)
  at-credit w a t = subst (λ k → Better (fst (observe (schedule w a t) S)) (turn k S))
    (same-credit w t (suc a) t) (better (schedule w a t))
