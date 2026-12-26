{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22A: the short way back leads to the very session that the ordinary one leaves,
-- for every number (`same-as-replay`). After a history it is the history's own session
-- (`back-again`), so every later request has the same reply and leaves the same session
-- (`goes-on`).
module CA22A.Exact where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime
open import CA14G.Machine using (Item; item; Waiting; module Keep)
open import CA14G.Demand using (ticks)
open import CA11J.Rounds
open import CA19J.Runs using (stepped; spent)
open import CA20J.Checkpoint using (Checkpoint; transitions; checkpoint; replay-all; restored; to-the-last; all-of-it)
open import CA20J.Remaining using (ends; over-by)
open import CA22A.Replay
open Keep using (Search; search′; state; advance; advanceC; opened)

private variable
  A : Set

------------------------------------------------------------------------
-- The answers that are held never decide what comes next, so they can be left out

private
  skip-is  : (T : Nat) (vs : List A) (ps : List (Item A)) (ws : List (Waiting A)) → skip T ps ws ≡ snd (paused (ticks by-one T (search′ zero (state vs ps ws))))
  skip-is? : (T : Nat) (d : Maybe Bool) (vs : List A) (ws : List (Waiting A)) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A) (p : List (Item A))
           → skip-on T (advanceC d [] ws n δ i l r p) ≡ snd (paused (ticks by-one T (search′ zero (advanceC d vs ws n δ i l r p))))
  skip-is zero    vs ps                            ws         = refl
  skip-is (suc T) vs []                            []         = idle T
    where
    idle : (T : Nat) → session [] [] ≡ snd (paused (ticks by-one T (search′ zero (state vs [] []))))
    idle zero    = refl
    idle (suc T) = idle T
  skip-is (suc T) vs []                            ws@(_ ∷ _) = skip-is T vs (opened zero ws []) []
  skip-is (suc T) vs (item n δ (ret v) ∷ p)        ws         = skip-is T (v ∷ vs) p ws
  skip-is (suc T) vs (item n δ (choice i l r) ∷ p) ws         = skip-is? T (decided i δ) vs ws n δ i l r p
  skip-is (suc T) vs (item n δ fail ∷ p)           ws         = skip-is T vs p ws
  skip-is? T (just false) vs ws n       δ i l r p = skip-is T vs _ ws
  skip-is? T (just true)  vs ws n       δ i l r p = skip-is T vs _ ws
  skip-is? T nothing      vs ws zero    δ i l r p = skip-is T vs p _
  skip-is? T nothing      vs ws (suc n) δ i l r p = skip-is T vs _ ws

opaque
  unfolding after-transitions

  -- So many transitions of any session, and the session that is left.
  is-stepped : (T : Nat) (x : Session A) → after-transitions T x ≡ snd (stepped T x)
  is-stepped T (session ps ws) = skip-is T [] ps ws

------------------------------------------------------------------------
-- From the beginning of a tree

module _ (first : Nat) (t : Tree A) where

  private
    x₀ = by-rounds first t

  -- For every number, also one that no history has.
  same-as-replay : (c : Checkpoint first t) → back-to first t (transitions c) ≡ snd (replay-all c)
  same-as-replay c = trans (is-stepped T x₀) (cong snd (sym (to-the-last T T x₀ (≤-refl T))))
    where T = transitions c

  -- For a history's number, the session of that history.
  back-again : (rs : List Request) → back-to first t (spent rs x₀) ≡ snd (serve rs x₀)
  back-again rs = trans (same-as-replay (checkpoint first t rs)) (cong snd (restored first t rs))

  goes-on : (rs qs : List Request) → serve qs (back-to first t (spent rs x₀)) ≡ serve qs (snd (serve rs x₀))
  goes-on rs qs = cong (serve qs) (back-again rs)

  -- Past the end nothing is refused. The search is just over.
  past-the-end : (T : Nat) → all-of-it first t ≤ T → state-of (back-to first t T) ≡ exhausted
  past-the-end T p = trans (cong state-of (is-stepped T x₀)) (over-by (all-of-it first t) T (resumed x₀) (snd (ends (resumed x₀))) p)
