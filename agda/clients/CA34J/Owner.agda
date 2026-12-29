{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34J, the part that runs: an owner of one CA33J session. Every command names the handle that the last accepted
-- answer gave. An accepted command uses its handle up and gives the next one, so a command that is delivered twice
-- counts once. A refused command leaves the owner as it was, and its handle stays good. There is no proof here.
module CA34J.Owner where

open import Kics.Base
open import Agda.Builtin.Nat using (_==_)
open import CA29J.Ask
open import CA30J.Tied
open import CA31J.Batch
open import CA33J.Session

------------------------------------------------------------------------
-- 1. Commands

-- The number of the owner's desk, and how many commands that owner had accepted when it gave this handle
record Handle : Set where
  constructor handle
  field
    desk   : Nat
    serial : Nat
open Handle public

data Act : Set where
  open-for : Code → Act                        -- the first opening, and each one behind a pause
  units    : Nat → Act
  pause    : Act
  close    : Act

record Command : Set where
  constructor command
  field
    via : Handle
    act : Act
open Command public

data Why : Set where
  not-current      : Why                       -- used up by an accepted command, of another desk, or never given
  over             : Why                       -- the owner has closed
  another-question : Why
  not-open         : Why
  open-already     : Why

------------------------------------------------------------------------
-- 2. The owner

module Owners {A : Set} (means : Code → Maybe (Question A)) where
  open Desk means
  open Sessions means

  data Holding : Set where
    waiting : Ticket → Holding                 -- not opened yet, or paused
    in-use  : {c : Code} → Session c → Holding
    over    : Holding

  record Owner : Set where
    constructor owner
    field
      number : Nat
      turn   : Nat
      holds  : Holding
  open Owner public

  -- Nothing is compared here. The first command has to be an opening.
  fresh : Nat → Ticket → Owner
  fresh d T = owner d 0 (waiting T)

  -- The only handle that this owner accepts
  current : Owner → Handle
  current O = handle (number O) (turn O)

  current? : Handle → Owner → Bool
  current? h O = (desk h == number O) && (serial h == turn O)

  -- What an accepted command is told, with the next handle if there is one
  data Said : Set where
    open-now : Handle → Said
    answered : Reply A → Handle → Said
    paused   : Handle → Said
    closed   : Said

  data Answer : Set where
    done    : Said → Answer
    refused : Why → Answer

  -- What an act does if the handle is right
  data Met : Set where
    met : (Handle → Said) → Holding → Met
    not : Why → Met

  met-by : {d : Code} → Maybe (Session d) → Met
  met-by nothing  = not another-question
  met-by (just S) = met open-now (in-use S)

  meet : Step → Act → Holding → Met
  meet step _            over        = not over
  meet step (open-for d) (waiting T) = met-by (opened d T)
  meet step (units _)    (waiting T) = not not-open
  meet step pause        (waiting T) = not not-open
  meet step close        (waiting T) = met (λ _ → closed) over
  meet step (open-for _) (in-use S)  = not open-already
  meet step (units k)    (in-use S)  = go (grant step k S)
    where
    go : Session _ → Met
    go S = met (answered (replied S)) (in-use S)
  meet step pause        (in-use S)  = met paused (waiting (at S))
  meet step close        (in-use S)  = met (λ _ → closed) over

  settled : Owner → Met → Answer × Owner
  settled O (met say H) = done (say (handle (number O) (suc (turn O)))) , owner (number O) (suc (turn O)) H
  settled O (not w)     = refused w , O

  why-not : Holding → Why
  why-not over = over
  why-not _    = not-current

  serve    : Step → Command → Owner → Answer × Owner
  serve-if : Bool → Step → Act → Owner → Answer × Owner
  serve step C O = serve-if (current? (via C) O) step (act C) O
  serve-if true  step a O = settled O (meet step a (holds O))
  serve-if false step a O = refused (why-not (holds O)) , O

  ----------------------------------------------------------------------
  -- 3. Finitely many commands, each to the owner that the one before it has left. THIS IS THE SEQUENCING that somebody has to
  -- provide: an owner is a value, and nothing here stops anybody from giving two commands to the same one.

  threaded : Step → List Command → Owner → List Answer × Owner
  threaded step []       O = [] , O
  threaded step (C ∷ Cs) O = go (serve step C O)
    where
    go : Answer × Owner → List Answer × Owner
    go p = (fst p ∷ fst (threaded step Cs (snd p))) , snd (threaded step Cs (snd p))

  -- A client who sees each answer, and so each handle, before the next command. `use` goes on itself, as in CA33J.
  data Client : Set where
    enough : Client
    send   : Command → (Answer → Client) → Client

  module _ {X : Set} (use : X → Answer → (X → X × Owner) → X × Owner) where

    talk : Step → Client → X → Owner → X × Owner
    talk step enough     x O = x , O
    talk step (send C f) x O = go (serve step C O)
      where
      go : Answer × Owner → X × Owner
      go p = use x (fst p) λ x → talk step (f (fst p)) x (snd p)
