{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35J, the part that runs: CA34J's owner, and beside it the last accepted act with its answer. If the answer
-- got lost, the same command can be delivered again. It gets that answer and grants nothing. Only the command
-- just before the current handle can be recovered, and only if it is the same in every part. There is no proof here.
module CA35J.Recovery where

open import Kics.Base
open import Agda.Builtin.Nat using (_==_)
open import CA29J.Ask
open import CA30J.Tied
open import CA31J.Batch
open import CA34J.Owner

same-act : Act → Act → Bool
same-act (open-for c) (open-for d) = same-code c d
same-act (units k)    (units j)    = k == j
same-act pause        pause        = true
same-act close        close        = true
same-act _            _            = false

module Keepers {A : Set} (means : Code → Maybe (Question A)) where
  open Desk means
  open Owners means

  -- An accepted act and what it was told. Its handle isn't stored: it is the one just before the owner's current one.
  record Kept : Set where
    constructor kept
    field
      what : Act
      told : Said
  open Kept public

  -- AT MOST ONE ANSWER is kept, by this type.
  record Keeper : Set where
    constructor keeper
    field
      holder : Owner
      last   : Maybe Kept
  open Keeper public

  starting : Nat → Ticket → Keeper
  starting d T = keeper (fresh d T) nothing

  data Response : Set where
    new      : Said → Response                 -- accepted now
    again    : Said → Response                 -- accepted before, and this was the answer. Nothing has changed.
    declined : Why → Response

  just-before? : Handle → Owner → Bool
  just-before? h O = (desk h == number O) && (suc (serial h) == turn O)

  -- What a command that the owner has refused gets. The handle is looked at first, so an old command costs no look at its code.
  repeated : Bool → Said → Why → Response
  repeated true  s w = again s
  repeated false s w = declined w

  recalled : Command → Owner → Maybe Kept → Why → Response
  recalled C O nothing           w = declined w
  recalled C O (just (kept a s)) w = repeated (just-before? (via C) O && same-act a (act C)) s w

  marked : Command → Keeper → Answer × Owner → Response × Keeper
  marked C K (done s    , O) = new s , keeper O (just (kept (act C) s))
  marked C K (refused w , O) = recalled C (holder K) (last K) w , K

  recover : Step → Command → Keeper → Response × Keeper
  recover step C K = marked C K (serve step C (holder K))

  -- Finitely many commands, each to the keeper that the one before it has left. As in CA34J this is the sequencing
  -- that somebody has to provide.
  delivered : Step → List Command → Keeper → List Response × Keeper
  delivered step []       K = [] , K
  delivered step (C ∷ Cs) K = go (recover step C K)
    where
    go : Response × Keeper → List Response × Keeper
    go p = (fst p ∷ fst (delivered step Cs (snd p))) , snd (delivered step Cs (snd p))

  ----------------------------------------------------------------------
  -- A line that loses answers. The command is delivered, then again after each lost answer, and only the last answer is heard.

  insisted : Step → Nat → Command → Keeper → Response × Keeper
  insisted step zero    C K = recover step C K
  insisted step (suc n) C K = insisted step n C (snd (recover step C K))

  -- For the sender an answer is the same, whether it comes for the first time or not.
  heard-as : Response → Answer
  heard-as (new s)      = done s
  heard-as (again s)    = done s
  heard-as (declined w) = refused w

  -- CA34J's clients over such a line: `lost i` answers to command number i get lost.
  module _ {X : Set} (use : X → Answer → (X → X × Keeper) → X × Keeper) (lost : Nat → Nat) where

    talk-over : Step → Nat → Client → X → Keeper → X × Keeper
    talk-over step i enough     x K = x , K
    talk-over step i (send C f) x K = go (insisted step (lost i) C K)
      where
      go : Response × Keeper → X × Keeper
      go p = use x (heard-as (fst p)) λ x → talk-over step (suc i) (f (heard-as (fst p))) x (snd p)
