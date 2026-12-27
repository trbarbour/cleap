{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25J, the part that runs: one client with CA24A's guard and CA24B's little memory.
-- Its events, its state and what it shows are CA23D's, and it declines a move by CA24A's rule
-- `while-able`. Only a replay is done in another way: by a walk that drops each answer when
-- it comes to it. A page still asks the store, since its answers are wanted.
--
-- CA24B's walk can't be taken as it stands. When the search is over too early it says
-- `nothing`, and a client that pays has to know how many transitions were made. This walk
-- says how many were not (`ran-out`). That is known there, so nothing is counted for it.
-- No proof is here; CA25J.Right has them.
module CA25J.Frugal where

open import Kics.Base
open import Kics.Runtime using (Tree)
open import Agda.Builtin.Nat using (_-_)
open import CA11F.Machine using (Item; item)
open import CA11J.Rounds using (Session; session)
open import CA11J.RoundsStores using (Keeping; list; compressed; Sessionᶜ; sessionᶜ; SessionIn)
open import CA14G.Machine using (Waiting; module Keep)
open import CA23D.Limited
open import CA24A.Declining using (Seen; Guarded; _charging_leaving_; while-able; declines; unmoved; let-through)
import CA17D.Machine as C

private variable
  A S : Set

------------------------------------------------------------------------
-- So many transitions, and no answer

data Walked (h : Keeping) (A : Set) : Set where
  came    : SessionIn h A → Walked h A
  ran-out : (unspent : Nat) → Walked h A     -- the search was over with so many to go

walkˡ    : Nat → List (Item A) → List (Waiting A) → Walked list A
walkˡ-on : Nat → Keep.State A → Walked list A
walkˡ zero    ps               ws         = came (session ps ws)
walkˡ (suc n) []               []         = ran-out (suc n)
walkˡ (suc n) []               ws@(_ ∷ _) = walkˡ n (Keep.opened zero ws []) []
walkˡ (suc n) (item k δ t ∷ p) ws         = walkˡ-on n (Keep.advance [] ws k δ t p)
walkˡ-on n (Keep.state _ ps ws) = walkˡ n ps ws

walkᶜ    : Nat → List (C.Item A) → List (C.Waiting A) → Walked compressed A
walkᶜ-on : Nat → C.State A → Walked compressed A
walkᶜ zero    ps                 ws         = came (sessionᶜ ps ws)
walkᶜ (suc n) []                 []         = ran-out (suc n)
walkᶜ (suc n) []                 ws@(_ ∷ _) = walkᶜ n (C.opened zero ws []) []
walkᶜ (suc n) (C.item k τ t ∷ p) ws         = walkᶜ-on n (C.advance [] ws k τ t p)
walkᶜ-on n (C.state _ ps ws) = walkᶜ n ps ws

walk : (h : Keeping) → Nat → SessionIn h A → Walked h A
walk list       n (session ps ws)  = walkˡ n ps ws
walk compressed n (sessionᶜ ps ws) = walkᶜ n ps ws

------------------------------------------------------------------------
-- The client

-- The end came after m transitions, before the number.
too-far : (T C m : Nat) → Step A
too-far T C m = told m (client T (C - m) refused)

-- n transitions were granted, and R were missing.
walked : (h : Keeping) (T C R n : Nat) → Walked h A → Step A
walked h T C R n (came x)    = told n (client T (C - n) (settled h (R - n) x))
walked h T C R n (ran-out u) = too-far T C (n - u)

module _ (build : S → Tree A) (first : Nat) (s : S) where

  replay : (h : Keeping) (T C R n : Nat) → SessionIn h A → Step A
  replay h T C R n x = walked h T C R n (walk h n x)

  frugal : Event → Client A → Step A
  frugal (work w) (client T C (replaying h r x)) = replay h T C (suc r) (granted w C (suc r)) x
  frugal e        c                              = step build first s e c

  unless : Bool → Event → Client A → Guarded A
  unless true  e c = unmoved c
  unless false e c = let-through (frugal e c)

  -- One event.
  safely : Event → Client A → Guarded A
  safely e c = unless (declines while-able e c) e c

  -- What is seen for each event with its charge, as soon as it is there.
  watch      : List Event → Client A → List (Seen A × Nat)
  watch-then : List Event → Guarded A → List (Seen A × Nat)
  watch []       c = []
  watch (e ∷ es) c = watch-then es (safely e c)
  watch-then es (o charging n leaving c) = (o , n) ∷ watch es c
