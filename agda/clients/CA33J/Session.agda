{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33J, the part that runs: CA32J's demands one at a time. The code of the question is compared once, when a
-- session is opened, and the session has that code in its type. Then the caller demands units and sees the reply
-- before anything else has to be known. A pause gives the ticket back, and going on is a new opening with a
-- new comparison. After closing there is nothing more to say. There is no proof here.
module CA33J.Session where

open import Kics.Base
open import CA29J.Ask
open import CA30J.Tied
open import CA31J.Batch

------------------------------------------------------------------------
-- 1. What can be done from an open session on. Nothing can stand behind `close`, and nothing but an opening behind a pause.

-- Fixed beforehand, as data
data History : Set where
  so-far    : History                          -- no more is known yet, and the session is open
  units     : Nat → History → History
  pause     : History
  pause-for : Code → History → History         -- a pause, and then an opening with this code
  close     : History

-- By a caller who sees each reply first. Each caller comes to an end, whatever the replies are.
data Caller (A : Set) : Set where
  so-far    : Caller A
  units     : Nat → (Reply A → Caller A) → Caller A
  pause     : Caller A
  pause-for : Code → Caller A → Caller A
  close     : Caller A

through : {X Y : Set} → (X → Y) → Maybe X → Maybe Y
through f nothing  = nothing
through f (just x) = just (f x)

------------------------------------------------------------------------
-- 2. Sessions

module Sessions {A : Set} (means : Code → Maybe (Question A)) where
  open Desk means

  -- Open for the question with the code c, and for no other one
  record Session (c : Code) : Set where
    constructor session
    field
      at      : Ticket
      checked : same-code (code at) c ≡ true
  open Session public

  -- THE ONLY COMPARISON
  open-if : (c : Code) (T : Ticket) (b : Bool) → same-code (code T) c ≡ b → Maybe (Session c)
  open-if c T false e = nothing
  open-if c T true  e = just (session T e)

  opened : (c : Code) → Ticket → Maybe (Session c)
  opened c T = open-if c T (same-code (code T) c) refl

  grant : {c : Code} → Step → Nat → Session c → Session c
  grant step k (session (ticket d q e s) h) = session (ticket d q e (step k s)) h

  replied : {c : Code} → Session c → Reply A
  replied S = reply-of (at S)

  -- How it ended, and who has the ticket then
  data End : Set where
    still    : Ticket → End                    -- in the open session
    waiting  : Ticket → End                    -- given back by a pause
    unopened : Ticket → End                    -- behind a pause another code came, and the ticket is as the pause left it
    closed   : End

  record Outcome : Set where
    constructor outcome
    field
      answers : List (Reply A)
      end     : End
  open Outcome public

  noting : Reply A → Outcome → Outcome
  noting r (outcome rs e) = outcome (r ∷ rs) e

  ----------------------------------------------------------------------
  -- 3. A history in a session

  follow     : Step → {c : Code} → History → Session c → Outcome
  follow-for : Step → {d : Code} → History → Ticket → Maybe (Session d) → Outcome
  follow step so-far          S = outcome [] (still (at S))
  follow step (units k h)    S = go (grant step k S)
    where
    go : Session _ → Outcome
    go S = noting (replied S) (follow step h S)
  follow step pause           S = outcome [] (waiting (at S))
  follow step (pause-for d h) S = follow-for step h (at S) (opened d (at S))
  follow step close           S = outcome [] closed
  follow-for step h T nothing  = outcome [] (unopened T)
  follow-for step h T (just S) = follow step h S

  history : Step → Code → History → Ticket → Maybe Outcome
  history step c h T = through (follow step h) (opened c T)

  ----------------------------------------------------------------------
  -- 4. A caller in a session. Each reply is handed to `use`, which goes on when it is done with it. So nobody keeps a list of
  -- replies, and what `use` works out before it goes on is its own choice.

  module _ {X : Set} (use : X → Reply A → (X → X × End) → X × End) where

    drive     : Step → {c : Code} → Caller A → X → Session c → X × End
    drive-for : Step → {d : Code} → Caller A → X → Ticket → Maybe (Session d) → X × End
    drive step so-far          x S = x , still (at S)
    drive step (units k f)    x S = go (grant step k S)
      where
      go : Session _ → X × End
      go S = use x (replied S) λ x → drive step (f (replied S)) x S
    drive step pause           x S = x , waiting (at S)
    drive step (pause-for d C) x S = drive-for step C x (at S) (opened d (at S))
    drive step close           x S = x , closed
    drive-for step C x T nothing  = x , unopened T
    drive-for step C x T (just S) = drive step C x S

    driven : Step → Code → Caller A → X → Ticket → Maybe (X × End)
    driven step c C x T = through (drive step C x) (opened c T)
