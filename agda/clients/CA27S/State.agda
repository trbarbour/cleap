{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27S, what computes. A line of solutions is prepared once (CA26S). What a fuel pays
-- for is kept as three runs of neighbouring points: the first one, those between, and the last
-- one. More fuel gives three new runs, and each of them only grows. So one step is the same
-- for a rising, a falling and a level price, and what it leaves is ready for the next one.
module CA27S.State where

open import Kics.Base
open import Kics.Runtime using (Status)
open import CA13D.Arithmetic using (_-_; _≤ᵇ_; smaller)
open import CA13D.Draws using (ended)
open import CA13D.General using (size)
open import CA26S.Line using (Found; none; found; Parts; parts; split; point; stretch; prepare)

------------------------------------------------------------------------
-- Runs of points

-- The number of the first point, and how many there are
record Span : Set where
  constructor span
  field
    from count : Nat
open Span public

record Held : Set where
  constructor held
  field
    first middle last : Span
open Held public

-- `split` puts the start behind the line if a falling price allows no point between. There
-- it is kept at n, and then every start and every end only moves outwards.
placed : (n : Nat) → Parts → Held
placed n (parts p (a , l) q) = held (span 0 (size p)) (span (smaller a n) l) (span n (size q))

holding : (b c fuel : Nat) → Found → Held
holding b c fuel none              = held (span 0 0) (span 0 0) (span 0 0)
holding b c fuel (found x y k j n) = placed n (split b c fuel x y k j n)

-- What a run gets before and after what it has
record Growth : Set where
  constructor growth
  field
    before after : Span
open Growth public

grown : Span → Span → Growth
grown (span a l) (span a′ l′) = growth (span a′ (a - a′)) (span (a + l) ((a′ + l′) - (a + l)))

------------------------------------------------------------------------
-- The rows, in the order of the line or from its other end

data Reading : Set where
  up down : Reading

descending : (x y k j a n : Nat) → List (Nat × Nat)
descending x y k j a zero    = []
descending x y k j a (suc n) = point x y k j (a + n) ∷ descending x y k j a n

rows : Reading → Found → Span → List (Nat × Nat)
rows r    none              s          = []
rows up   (found x y k j n) (span a l) = stretch x y k j a l
rows down (found x y k j n) (span a l) = descending x y k j a l

Rows : Set
Rows = List (Nat × Nat)

record Three (A : Set) : Set where
  constructor three
  field
    part₁ part₂ part₃ : A
open Three public

-- What a client has, and what it is sent: for each part the rows that go before and after it
shown : Reading → Found → Held → Three Rows
shown up   f (held p q r) = three (rows up f p) (rows up f q) (rows up f r)
shown down f (held p q r) = three (rows down f r) (rows down f q) (rows down f p)

sent-for : Reading → Found → Growth → Rows × Rows
sent-for up   f (growth s t) = rows up f s , rows up f t
sent-for down f (growth s t) = rows down f t , rows down f s

Delivery : Set
Delivery = Three (Rows × Rows)

delivery : Reading → Found → (old new : Held) → Delivery
delivery up   f (held p q r) (held p′ q′ r′) = three (sent-for up f (grown p p′)) (sent-for up f (grown q q′)) (sent-for up f (grown r r′))
delivery down f (held p q r) (held p′ q′ r′) = three (sent-for down f (grown r r′)) (sent-for down f (grown q q′)) (sent-for down f (grown p p′))

around : Rows × Rows → Rows → Rows
around (us , ws) vs = us ++ (vs ++ ws)

-- The client's side needs no number.
take : Delivery → Three Rows → Three Rows
take (three d e g) (three us vs ws) = three (around d us) (around e vs) (around g ws)

flat : Three Rows → Rows
flat (three us vs ws) = us ++ (vs ++ ws)

------------------------------------------------------------------------
-- One session: the prepared line, the fuel so far, and the three runs for it

record Session : Set where
  constructor session
  field
    b c fuel : Nat
    line     : Found
    runs     : Held
open Session public

opened : (b c fuel : Nat) → Found → Session
opened b c fuel f = session b c fuel f (holding b c fuel f)

status-of : Session → Status
status-of s = ended ((b s + c s) ≤ᵇ fuel s)

-- The new runs are made once, sent and kept.
moved : Reading → Session → (fuel : Nat) → Held → Session × Delivery
moved r s fuel h = session (b s) (c s) fuel (line s) h , delivery r (line s) (runs s) h

extend : Reading → Nat → Session → Session × Delivery
extend r g s = moved r s (fuel s + g) (holding (b s) (c s) (fuel s + g) (line s))

-- A client that takes what is sent for each grant, one after the other
follow : Reading → List Nat → Session × Three Rows → Session × Three Rows
follow r []       (s , vs) = s , vs
follow r (g ∷ gs) (s , vs) = with-sent (extend r g s)
  where
  with-sent : Session × Delivery → Session × Three Rows
  with-sent (s′ , d) = follow r gs (s′ , take d vs)

total : List Nat → Nat
total []       = 0
total (g ∷ gs) = g + total gs

-- 2x + 3y = t, x up to b and y up to c
offer-line : (t b c : Nat) → Found
offer-line t b c = prepare 1 2 t b c

start : Reading → (t b c fuel : Nat) → Session × Three Rows
start r t b c fuel = with-line (offer-line t b c)
  where
  with-session : Session → Session × Three Rows
  with-session s = s , shown r (line s) (runs s)
  with-line : Found → Session × Three Rows
  with-line f = with-session (opened b c fuel f)
