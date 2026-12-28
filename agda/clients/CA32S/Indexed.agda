{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32S, the part that runs: CA32L's clears over CA32K's sessions, which stand in a map
-- under their names, with CA31S's table of entries. Who keeps an index is read from the table:
-- its row says how many other sessions refer to it, and only the sessions that were named are
-- looked up. So a clear that changes nothing never passes over the sessions.
--
-- The acts, and when a clear is made, are CA32L's. Every other command is CA32K's. No proof is here.
module CA32S.Indexed where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA28Q.Bounded using (Bounded ; evict)
open import CA30K.Pool using (Question ; live ; is ; tagged ; Command ; cleared ; declined ; no-session)
open import CA31K.Rows using () renaming (find to row-of)
open import CA31L.Common using (Member ; member ; entry-of ; given)
open import CA31S.Counted using (Table ; table ; no-rows ; extended ; for-all)
open import CA32K.Named public renaming (each to each-entry)
open import CA32L.Thrift public using (Act ; each ; together ; thrifty ; as-command ; Clearing ; left ; frees ; clearing)

private variable
  A : Set

------------------------------------------------------------------------
-- 1. Who keeps an index

-- What the table says of an entry: how many others refer to it beside the first one
others-in : Nat → Table → Nat
others-in j t = by (row-of j (Table.rows t))
  where
  by : Maybe (Nat × Nat) → Nat
  by nothing        = 0
  by (just (n , _)) = n

-- How many of the sessions with these names have the entry. A name that was looked up is taken
-- out of the map for the rest of the count, so one that is given twice counts once. The map of
-- the pool isn't changed.
given-up   : Nat → List Nat → Index (Member A) → Nat
given-up-1 : Nat → List Nat → Path → Index (Member A) → Maybe (Member A) → Nat
given-up j []       T = 0
given-up j (n ∷ ns) T = given-up-1 j ns (path n) T (find T (path n))
given-up-1 j ns p T nothing  = given-up j ns T
given-up-1 j ns p T (just M) = one-if (is j (entry-of M)) + given-up j ns (drop p T)

------------------------------------------------------------------------
-- 2. Acts

module _ {A : Set} where

  -- The smaller index goes to each member that has the larger one or none, and takes the row's place.
  given-back : (s b x i m : Nat) → Index (Member A) → Clearing → (q : Question A) → Bounded A (Question.width q) → (family entry : Nat) → Table → Step A
  given-back s b x i m T left  q S′ f j t = (cleared , named s b x i m T) , t
  given-back s b x i m T frees q S′ f j t = (cleared , named s b x (suc i) m (each-entry (given f (just j) q S′ i) T)) , for-all i (total (serves f (just j)) T - 1) (Bounded.used S′) (extended (just j) t)

  on-together : (s b x i m : Nat) → List Nat → List Bool → Path → Index (Member A) → Maybe (Member A) → Table → Step A
  on-together s b x i m ns bs p T nothing                                            t = (declined no-session , named s b x i m T) , t
  on-together s b x i m ns bs p T (just (member (tagged (live n q S) nothing) f))  t = (cleared , named s b x i m T) , t
  on-together s b x i m ns bs p T (just (member (tagged (live n q S) (just j)) f)) t = go (evict bs S)
    where
    go : Bounded A (Question.width q) → Step A
    go S′ = given-back s b x i m T (clearing (others-in j t - given-up j ns (drop p T)) (Bounded.used S) (Bounded.used S′)) q S′ f j t

  indexed : Act A → Named A → Table → Step A
  indexed (each c)           P                     t = step c P t
  indexed (together n ns bs) (named s b x i m T) t = go (path n)
    where
    go : Path → Step A
    go p = on-together s b x i m ns bs p T (find T p) t

  -- What is told, and the pool and the table behind each act. `onward` brings the table and the
  -- number of sessions up to date with each act.
  acts-by : List (Act A) → Named A → Table → List (Step A)
  acts-by []       P t = []
  acts-by (a ∷ as) P t = onward (acts-by as) (indexed a P t)
