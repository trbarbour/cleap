{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32J, the theorems, for all questions, codes, tickets, lists of units and lengths of a piece. All
-- pieces together are CA31J's batch (2). Stopped behind any piece, the caller has the batch of the
-- demands up to there, and the rest of them gives what is left of the whole batch (3).
module CA32J.Exact where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime using (_≤_)
open import CA15C.Finite using (size)
open import CA29J.Ask
open import CA29J.Exact using (Decisive)
open import CA30J.Exact using (same-means)
open import CA30J.Tied
open import CA31J.Batch
open import CA31J.Exact using (Each ; two-batches ; after-the-end ; points ; module Once)
open import CA14C.Program using (map)
open import CA32J.Pieces

private variable
  A X : Set

------------------------------------------------------------------------
-- 1. Pieces of a list

together : List (List X) → List X
together []         = []
together (xs ∷ xss) = xs ++ together xss

private
  -- All of it, and each later piece has its first element and n more at most.
  Short : Nat → List X → Set
  Short n xs = (1 ≤ size xs) × (size xs ≤ suc n)

  fill-right : (n r : Nat) (xs : List X) → (fst (fill n r xs) ++ together (snd (fill n r xs)) ≡ xs) × ((size (fst (fill n r xs)) ≤ r) × Each (Short n) (snd (fill n r xs)))
  fill-right n r       []       = refl , (tt , tt)
  fill-right n zero    (x ∷ xs) with fill n n xs | fill-right n n xs
  ... | c , cs | e , (l , es) = cong (x ∷_) e , (tt , ((tt , l) , es))
  fill-right n (suc r) (x ∷ xs) with fill n r xs | fill-right n r xs
  ... | c , cs | e , (l , es) = cong (x ∷_) e , (l , es)

nothing-lost : (n : Nat) (xs : List X) → together (in-pieces n xs) ≡ xs
nothing-lost n []       = refl
nothing-lost n (x ∷ xs) = cong (x ∷_) (fst (fill-right n n xs))

all-short : (n : Nat) (xs : List X) → Each (λ ys → (1 ≤ size ys) × (size ys ≤ suc n)) (in-pieces n xs)
all-short n []       = tt
all-short n (x ∷ xs) = (tt , fst (snd (fill-right n n xs))) , snd (snd (fill-right n n xs))

------------------------------------------------------------------------
-- 2. All pieces are one batch, however the demands are divided, and whatever the step is.

private
  assoc : (as bs cs : List X) → (as ++ bs) ++ cs ≡ as ++ (bs ++ cs)
  assoc []       bs cs = refl
  assoc (a ∷ as) bs cs = cong (a ∷_) (assoc as bs cs)

  before : {q : Question A} → List (Reply A) → Run q → Run q
  before rs (run ss t) = run (rs ++ ss) t

  -- One batch of the first piece and the rest
  opened : (step : Step) {q : Question A} (ks ls : List Nat) (s : Saved q) → each-of step (ks ++ ls) s ≡ before (replies (each-of step ks s)) (each-of step ls (last (each-of step ks s)))
  opened = two-batches

PIECES : (step : Step) {q : Question A} (kss : List (List Nat)) (s : Saved q) → joined s (each-piece step kss s) ≡ each-of step (together kss) s
PIECES step []         s = refl
PIECES step (ks ∷ kss) s = trans (cong (before (replies (each-of step ks s))) (PIECES step kss (last (each-of step ks s)))) (sym (opened step ks (together kss) s))

------------------------------------------------------------------------
-- 3. The first m pieces, and the others

first-pieces other-pieces : Nat → List (List X) → List (List X)
first-pieces zero    xss        = []
first-pieces (suc m) []         = []
first-pieces (suc m) (xs ∷ xss) = xs ∷ first-pieces m xss
other-pieces zero    xss        = xss
other-pieces (suc m) []         = []
other-pieces (suc m) (_ ∷ xss)  = other-pieces m xss

divided : (m : Nat) (xss : List (List X)) → together (first-pieces m xss) ++ together (other-pieces m xss) ≡ together xss
divided zero    xss        = refl
divided (suc m) []         = refl
divided (suc m) (xs ∷ xss) = trans (assoc xs (together (first-pieces m xss)) (together (other-pieces m xss))) (cong (xs ++_) (divided m xss))

TAKEN : (step : Step) {q : Question A} (m : Nat) (kss : List (List Nat)) (s : Saved q) → taken m s (each-piece step kss s) ≡ each-of step (together (first-pieces m kss)) s
TAKEN step zero    kss        s = refl
TAKEN step (suc m) []         s = refl
TAKEN step (suc m) (ks ∷ kss) s = trans (cong (before (replies (each-of step ks s))) (TAKEN step m kss (last (each-of step ks s)))) (sym (opened step ks (together (first-pieces m kss)) s))

------------------------------------------------------------------------
-- 4. At the desk

private
  is-true : (t : Bool) → (t ≡ true) ⊎ (t ≡ false)
  is-true true  = inl refl
  is-true false = inr refl

  through : {X Y : Set} → (X → Y) → Maybe X → Maybe Y
  through f nothing  = nothing
  through f (just x) = just (f x)

module Exactly {A : Set} (means : Code → Maybe (Question A)) where
  open Desk means
  open Batches means
  open Streams means
  open Once means using (own-code)

  -- THE SPLIT DOESN'T SHOW: for every code, right or wrong, and for every list of units, also the empty one,
  -- all pieces give CA31J's replies and its ticket, or both refuse.
  pieces-are-batch : (step : Step) (n : Nat) (c : Code) (ks : List Nat) (T : Ticket) → through all-of (serve step n c ks T) ≡ batch step c ks T
  pieces-are-batch step n c ks T = by (same-code (code T) c)
    where
    by : (t : Bool) → through all-of (serveC t step n ks T) ≡ batchC t step ks T
    by true  = cong (λ r → just (onto T r)) (trans (PIECES step (in-pieces n ks) (held T)) (cong (λ ks → each-of step ks (held T)) (nothing-lost n ks)))
    by false = refl

  refuses : (step : Step) (n : Nat) (c : Code) (ks : List Nat) (T : Ticket) → (code T ≡ c → ⊥) → serve step n c ks T ≡ nothing
  refuses step n c ks T no = by (is-true (same-code (code T) c))
    where
    by : (same-code (code T) c ≡ true) ⊎ (same-code (code T) c ≡ false) → serve step n c ks T ≡ nothing
    by (inl e) = ⊥-elim (no (same-means (code T) c e))
    by (inr e) = cong (λ t → serveC t step n ks T) e

  -- STOPPED AFTER m PIECES: the replies and the ticket are those of a batch with the demands of these pieces alone.
  stopped-is-batch : (step : Step) (n m : Nat) (c : Code) (ks : List Nat) (T : Ticket) → through (stopped m) (serve step n c ks T) ≡ batch step c (together (first-pieces m (in-pieces n ks))) T
  stopped-is-batch step n m c ks T = by (same-code (code T) c)
    where
    by : (t : Bool) → through (stopped m) (serveC t step n ks T) ≡ batchC t step (together (first-pieces m (in-pieces n ks))) T
    by true  = cong (λ r → just (onto T r)) (TAKEN step m (in-pieces n ks) (held T))
    by false = refl

  -- AND WHO GOES ON has lost nothing: the other demands, on the ticket of the stop, complete the batch.
  followed : Step → List Nat → Served → Maybe Served
  followed step ls (served rs T) = through (λ (served ss U) → served (rs ++ ss) U) (batch step (code T) ls T)

  goes-on-as-batch : (step : Step) (n m : Nat) (ks : List Nat) (T : Ticket)
                   → followed step (together (other-pieces m (in-pieces n ks))) (onto T (each-of step (together (first-pieces m (in-pieces n ks))) (held T))) ≡ batch step (code T) ks T
  goes-on-as-batch step n m ks T = trans (cong (through _) (own-code step later (ticket (code T) (about T) (coded T) (last first))))
    (sym (trans (own-code step ks T) (cong (λ r → just (onto T r)) (trans (cong (λ ks → each-of step ks (held T)) (sym both)) (opened step front later (held T))))))
    where
    front = together (first-pieces m (in-pieces n ks))
    later = together (other-pieces m (in-pieces n ks))
    first = each-of step front (held T)
    both : front ++ later ≡ ks
    both = trans (divided m (in-pieces n ks)) (nothing-lost n ks)

-- STOPPING AT A DECISIVE REPLY keeps back no news: each reply that would have followed has the same verdict and state, and only gives its units back.
no-news : {q : Question A} (m : Nat) (kss : List (List Nat)) (s : Saved q) → Decisive (says (now (last (taken m s (each-piece short kss s))))) → (ks : List Nat)
        → replies (each-of short ks (last (taken m s (each-piece short kss s))))
          ≡ map (λ c → reply (says (now (last (taken m s (each-piece short kss s))))) c (state (now (last (taken m s (each-piece short kss s)))))) (points (credit (now (last (taken m s (each-piece short kss s))))) ks)
no-news m kss s d ks = after-the-end (last (taken m s (each-piece short kss s))) d ks
