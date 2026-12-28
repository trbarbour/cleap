{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32J, the part that runs: CA31J's batch of demands in pieces of a bounded length. The code is compared
-- once, before the first piece and also if there is no demand. Behind each piece stands the ticket as it is
-- then, so a caller can use the replies of a piece, let them go, and stop or go on at that point.
module CA32J.Pieces where

open import Kics.Base
open import CA29J.Ask
open import CA30J.Tied
open import CA31J.Batch

private variable
  A : Set

------------------------------------------------------------------------
-- 1. Pieces of at most n + 1 demands, none of them empty

-- With room for r more in the piece that is open: the rest of this piece, and the later ones. The pair behind
-- is only taken apart where its parts are used. So the first piece is there before the list is read any further.
fill : {X : Set} (n r : Nat) → List X → List X × List (List X)
fill n r       []       = [] , []
fill n zero    (x ∷ xs) = by (fill n n xs)
  where
  by : List _ × List (List _) → List _ × List (List _)
  by p = [] , ((x ∷ fst p) ∷ snd p)
fill n (suc r) (x ∷ xs) = by (fill n r xs)
  where
  by : List _ × List (List _) → List _ × List (List _)
  by p = (x ∷ fst p) , snd p

in-pieces : {X : Set} → Nat → List X → List (List X)
in-pieces n []       = []
in-pieces n (x ∷ xs) = by (fill n n xs)
  where
  by : List _ × List (List _) → List (List _)
  by p = (x ∷ fst p) ∷ snd p

------------------------------------------------------------------------
-- 2. The demands of each piece, one after the other, on a saved reply

-- The replies of a piece, the saved reply behind it, and what follows
data Pieces {A : Set} (q : Question A) : Set where
  end   : Pieces q
  piece : List (Reply A) → Saved q → Pieces q → Pieces q

each-piece : Step → {q : Question A} → List (List Nat) → Saved q → Pieces q
each-piece step []         s = end
each-piece step (ks ∷ kss) s = go (each-of step ks s)
  where
  go : Run _ → Pieces _
  go (run rs s) = piece rs s (each-piece step kss s)

-- What a caller has who takes m pieces from here and then stops: their replies, and the saved reply to go on from
taken : {q : Question A} → Nat → Saved q → Pieces q → Run q
taken zero    s p              = run [] s
taken (suc m) s end            = run [] s
taken (suc m) _ (piece rs s p) = go (taken m s p)
  where
  go : Run _ → Run _
  go (run ss t) = run (rs ++ ss) t

-- And one who takes all of them
joined : {q : Question A} → Saved q → Pieces q → Run q
joined s end            = run [] s
joined _ (piece rs s p) = go (joined s p)
  where
  go : Run _ → Run _
  go (run ss t) = run (rs ++ ss) t

------------------------------------------------------------------------
-- 3. At the desk

module Streams {A : Set} (means : Code → Maybe (Question A)) where
  open Desk means
  open Batches means

  -- Only for the ticket that was compared
  record Stream : Set where
    constructor stream
    field
      from   : Ticket
      pieces : Pieces (about from)
  open Stream public

  serve  : Step → Nat → Code → List Nat → Ticket → Maybe Stream
  serveC : Bool → Step → Nat → List Nat → Ticket → Maybe Stream
  serve step n c ks T = serveC (same-code (code T) c) step n ks T
  serveC true  step n ks T = just (stream T (each-piece step (in-pieces n ks) (held T)))
  serveC false step n ks T = nothing

  all-of : Stream → Served
  all-of (stream T p) = onto T (joined (held T) p)

  -- Stopped after m pieces. The ticket goes on from there.
  stopped : Nat → Stream → Served
  stopped m (stream T p) = onto T (taken m (held T) p)
