{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28Q, the part that runs: CA27G's index with a limit on the places it keeps. A number
-- past the last success is answered from the count alone. For any other one, the places that
-- it would add are counted before a new index is kept. If there are none, the session stays as
-- it is. If they don't fit, the answer is made and the longer index is dropped. A caller may
-- drop any part of the index at any time. No proof is here.
module CA28Q.Bounded where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Runtime using (ID ; Tree ; Decisions)
open import CA14C.Program using (Keys ; Bits)
open import CA22H.Index using (Index ; start)
open import CA23P.Select using (from-index)
open import CA25F.Select using (Path ; Won ; kept ; total)
open import CA27G.Index

private variable
  A : Set

------------------------------------------------------------------------
-- 1. What a number would add. Every open key has a place on each way down, so below the first
-- place that wasn't read all of them are new.

opens : (m : Nat) → Bits m → Nat
opens zero    _            = 0
opens (suc m) (true , fs)  = suc (opens m fs)
opens (suc m) (false , fs) = opens m fs

adds    : (m : Nat) (fs : Bits m) → Held A m fs → Nat → Nat
adds-at : (m : Nat) (fs : Bits m) → Place (Held A m fs) → Nat → Nat
in-one  : Bool → (m : Nat) (fs : Bits m) → Nat → (l r : Held A m fs) → Nat → Nat
adds zero    _            c          k = 0
adds (suc m) (false , fs) t          k = adds m fs t k
adds (suc m) (true , fs)  (unread _) k = suc (opens m fs)
adds (suc m) (true , fs)  (read p)   k = adds-at m fs p k
adds-at m fs (same s t)    k = in-one (k < s) m fs s t t k
adds-at m fs (split s l r) k = in-one (k < s) m fs s l r k
in-one true  m fs s l r k = adds m fs l k
in-one false m fs s l r k = adds m fs r (k - s)

------------------------------------------------------------------------
-- 2. Part of an index is dropped: everything below the place that these bits lead to. Its paths
-- are taken from the first list again, so what is above needn't hold them.

dropped    : (m : Nat) (fs : Bits m) → Keys m → List Bool → List (Path A) → Held A m fs → Held A m fs
dropped-at : (m : Nat) (fs : Bits m) → ID → Keys m → Bool → List Bool → List (Path A) → Place (Held A m fs) → Place (Held A m fs)
dropped m       fs           ws       []       cs t          = seat m fs (ready cs)
dropped zero    _            _        (_ ∷ _)  cs c          = c
dropped (suc m) (false , fs) (_ , is) (b ∷ bs) cs t          = dropped m fs is (b ∷ bs) cs t
dropped (suc m) (true , fs)  (i , is) (b ∷ bs) cs (unread c) = unread c
dropped (suc m) (true , fs)  (i , is) (b ∷ bs) cs (read p)   = read (dropped-at m fs i is b bs cs p)
dropped-at m fs i is b     bs cs (same s t)    = same s (dropped m fs is bs (kept i false cs) t)
dropped-at m fs i is false bs cs (split s l r) = split s (dropped m fs is bs (kept i false cs) l) r
dropped-at m fs i is true  bs cs (split s l r) = split s l (dropped m fs is bs (kept i true cs) r)

-- The places above the part that is dropped. They are made anew.
above    : (m : Nat) (fs : Bits m) → List Bool → Held A m fs → Nat
above-at : (m : Nat) (fs : Bits m) → Bool → List Bool → Place (Held A m fs) → Nat
above m       fs           []       t          = 0
above zero    _            (_ ∷ _)  c          = 0
above (suc m) (false , fs) (b ∷ bs) t          = above m fs (b ∷ bs) t
above (suc m) (true , fs)  (b ∷ bs) (unread _) = 0
above (suc m) (true , fs)  (b ∷ bs) (read p)   = suc (above-at m fs b bs p)
above-at m fs b     bs (same _ t)    = above m fs bs t
above-at m fs false bs (split _ l _) = above m fs bs l
above-at m fs true  bs (split _ _ r) = above m fs bs r

places-in : (m : Nat) (fs : Bits m) → Held A m fs → Nat
places-in m fs t = Amount.places (weigh m fs t)

------------------------------------------------------------------------
-- 3. What a caller uses

record Bounded (A : Set) (m : Nat) : Set where
  constructor bounded
  field
    limit : Nat
    found : List (Path A)  -- all successful paths, for a part that is dropped
    size  : Nat            -- how many successes there are
    used  : Nat            -- how many places the index has
    index : Session A m

places : {m : Nat} → Session A m → Nat
places s = Amount.places (held-by s)

bounded-by : Nat → (m : Nat) → Keys m → Nat → Decisions → Tree A → Bounded A m
bounded-by {A} l m ws f δ t = from (start m ws δ)
  where
  at : Index → List (Path A) → Bounded A m
  at n cs = bounded l cs (total cs) 0 (session ws δ (first-open m ws n) (seat m (first-open m ws n) (ready cs)))
  from : Index → Bounded A m
  from n = at n (winning (from-index f δ n t))

adding : {m : Nat} → Session A m → Nat → Nat
adding {m = m} (session _ _ fs t) k = adds m fs t k

-- Is something added, and does it fit?
data Room : Set where
  nothing-new fits full : Room

if-room : Bool → Room
if-room true  = fits
if-room false = full

room : (new used limit : Nat) → Room
room zero    u l = nothing-new
room (suc n) u l = if-room (u + n < l)

Reply : Set → Nat → Set
Reply A m = Maybe (Won m A) × Bounded A m

settled : {m : Nat} → Room → Nat → Bounded A m → Maybe (Won m A) × Session A m → Reply A m
settled fits        n (bounded l cs s u _) (a , t) = a , bounded l cs s (u + n) t
settled nothing-new n S                    (a , _) = a , S
settled full        n S                    (a , _) = a , S

with-new : {m : Nat} → Nat → Bounded A m → Nat → Reply A m
with-new n S k = settled (room n (Bounded.used S) (Bounded.limit S)) n S (ask (Bounded.index S) k)

in-range : {m : Nat} → Bool → Bounded A m → Nat → Reply A m
in-range false S k = nothing , S
in-range true  S k = with-new (adding (Bounded.index S) k) S k

request : {m : Nat} → Bounded A m → Nat → Reply A m
request S k = in-range (k < Bounded.size S) S k

evict : {m : Nat} → List Bool → Bounded A m → Bounded A m
evict {A} {m} bs (bounded l cs s u (session ws δ fs t)) = recounted (session ws δ fs (dropped m fs ws bs cs t))
  where
  recounted : Session A m → Bounded A m
  recounted t = bounded l cs s (places t) t
