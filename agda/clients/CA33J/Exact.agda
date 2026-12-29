{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33J, the theorems, for all questions, codes, tickets, steps, histories and callers. A history is CA31J's
-- batch of the demands in it, with the same refusals and the same ticket (2). What a longer history adds never
-- changes an earlier reply (3). A code of another question is refused at each opening (4). A caller who sees the replies has
-- one of the histories, and the replies are used in that order (5).
module CA33J.Exact where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import CA29J.Ask
open import CA30J.Exact using (same-means)
open import CA30J.Tied
open import CA31J.Batch
open import CA31J.Exact using (two-batches ; module Once)
open import CA33J.Session

------------------------------------------------------------------------
-- 1. What a history asks for, if the ticket has the code c

data How : Set where
  still waiting unopened closed : How

demands     : Code → History → List Nat
demands-if  : Bool → Code → History → List Nat
demands c so-far          = []
demands c (units k h)    = k ∷ demands c h
demands c pause           = []
demands c (pause-for d h) = demands-if (same-code c d) c h
demands c close           = []
demands-if true  c h = demands c h
demands-if false c h = []

how    : Code → History → How
how-if : Bool → Code → History → How
how c so-far          = still
how c (units _ h)    = how c h
how c pause           = waiting
how c (pause-for d h) = how-if (same-code c d) c h
how c close           = closed
how-if true  c h = how c h
how-if false c h = unopened

-- The first n moves, and then the session is open
upto : Nat → History → History
upto zero    h               = so-far
upto (suc n) (units k h)    = units k (upto n h)
upto (suc n) (pause-for d h) = pause-for d (upto n h)
upto (suc n) h               = h

module Exactly {A : Set} (means : Code → Maybe (Question A)) where
  open Desk means
  open Batches means renaming (noting to noting-batch)
  open Sessions means renaming (answers to replies-of)
  open Once means using (own-code ; batch-refuses)

  ends : How → Ticket → End
  ends still    T = still T
  ends waiting  T = waiting T
  ends unopened T = unopened T
  ends closed   T = closed

  seen : How → Served → Outcome
  seen e (served rs T) = outcome rs (ends e T)

  ----------------------------------------------------------------------
  -- 2. A HISTORY IS ONE BATCH

  go-as-batch : (step : Step) {c : Code} (h : History) (S : Session c) → follow step h S ≡ seen (how (code (at S)) h) (onto (at S) (each-of step (demands (code (at S)) h) (held (at S))))
  go-as-batch step so-far          S = refl
  go-as-batch step (units k h)    S = cong (noting (replied (grant step k S))) (go-as-batch step h (grant step k S))
  go-as-batch step pause           S = refl
  go-as-batch step (pause-for d h) S = by (same-code (code T) d) refl
    where
    T = at S
    by : (b : Bool) (e : same-code (code T) d ≡ b) → follow-for step h T (open-if d T b e) ≡ seen (how-if b (code T) h) (onto T (each-of step (demands-if b (code T) h) (held T)))
    by false e = refl
    by true  e = go-as-batch step h (session {c = d} T e)
  go-as-batch step close           S = refl

  HISTORY : (step : Step) (c : Code) (h : History) (T : Ticket) → history step c h T ≡ through (seen (how (code T) h)) (batch step c (demands (code T) h) T)
  HISTORY step c h T = by (same-code (code T) c) refl
    where
    by : (b : Bool) (e : same-code (code T) c ≡ b) → through (follow step h) (open-if c T b e) ≡ through (seen (how (code T) h)) (batchC b step (demands (code T) h) T)
    by false e = refl
    by true  e = cong just (go-as-batch step h (session {c = c} T e))

  ----------------------------------------------------------------------
  -- 3. EACH PREFIX is a history too, and so it is the batch of the demands up to there. Its replies stay when the history goes on.

  after-that : (c : Code) (n : Nat) (h : History) → Σ (List Nat) λ ks → demands c h ≡ demands c (upto n h) ++ ks
  after-that c zero    h               = demands c h , refl
  after-that c (suc n) so-far          = [] , refl
  after-that c (suc n) (units k h)    = fst (after-that c n h) , cong (k ∷_) (snd (after-that c n h))
  after-that c (suc n) pause           = [] , refl
  after-that c (suc n) (pause-for d h) = by (same-code c d)
    where
    by : (b : Bool) → Σ (List Nat) λ ks → demands-if b c h ≡ demands-if b c (upto n h) ++ ks
    by true  = after-that c n h
    by false = [] , refl
  after-that c (suc n) close           = [] , refl

  never-revised : (step : Step) {c : Code} (n : Nat) (h : History) (S : Session c) → Σ (List (Reply A)) λ rs → replies-of (follow step h S) ≡ replies-of (follow step (upto n h) S) ++ rs
  never-revised step n h S = replies (each-of step later (last (each-of step front s)))
                           , trans (cong replies-of (go-as-batch step h S))
                               (trans (cong (λ ks → replies (each-of step ks s)) (snd (after-that d n h)))
                                 (trans (cong replies (two-batches step front later s)) (cong (_++ replies (each-of step later (last (each-of step front s)))) (sym (cong replies-of (go-as-batch step (upto n h) S))))))
    where
    d = code (at S)
    s = held (at S)
    front = demands d (upto n h)
    later = fst (after-that d n h)

  ----------------------------------------------------------------------
  -- 4. OPENING

  private
    is-true : (t : Bool) → (t ≡ true) ⊎ (t ≡ false)
    is-true true  = inl refl
    is-true false = inr refl

    not-open : (c : Code) (T : Ticket) → (code T ≡ c → ⊥) → opened c T ≡ nothing
    not-open c T no = by (same-code (code T) c) refl
      where
      by : (b : Bool) (e : same-code (code T) c ≡ b) → open-if c T b e ≡ nothing
      by true  e = ⊥-elim (no (same-means (code T) c e))
      by false e = refl

  -- Whoever has a session for c has a ticket of the question c, and demands don't change that.
  whose : {c : Code} (S : Session c) → code (at S) ≡ c
  whose S = same-means (code (at S)) _ (checked S)

  -- Another code opens nothing, whatever would come then: no demand at all, or closing before the first one
  refuses : (step : Step) (c : Code) (h : History) (T : Ticket) → (code T ≡ c → ⊥) → history step c h T ≡ nothing
  refuses step c h T no = cong (through (follow step h)) (not-open c T no)

  -- So it is behind a pause. No unit is granted, and the ticket is still the one of the pause.
  asks-again : (step : Step) {c : Code} (d : Code) (h : History) (S : Session c) → (d ≡ c → ⊥) → follow step (pause-for d h) S ≡ outcome [] (unopened (at S))
  asks-again step d h S no = cong (follow-for step h (at S)) (not-open d (at S) λ e → no (trans (sym e) (whose S)))

  -- With the same code the pause doesn't show.
  pause-is-silent : (step : Step) {c : Code} (h : History) (S : Session c) → follow step (pause-for (code (at S)) h) S ≡ follow step h S
  pause-is-silent step h S = by (same-code (code T) (code T)) refl (own-code more [] T)
    where
    T = at S
    by : (b : Bool) (e : same-code (code T) (code T) ≡ b) → batchC b more [] T ≡ just (served [] T) → follow-for step h T (open-if (code T) T b e) ≡ follow step h S
    by true  e _ = trans (go-as-batch step h (session {c = code T} T e)) (sym (go-as-batch step h S))
    by false e ()

  -- Closed before the first demand: no reply, and nobody has a ticket. The code was compared all the same.
  cancelled : (step : Step) (c : Code) (T : Ticket) → history step c close T ≡ through (λ _ → outcome [] closed) (batch step c [] T)
  cancelled step c T = by (same-code (code T) c) refl
    where
    by : (b : Bool) (e : same-code (code T) c ≡ b) → through (follow step {c} close) (open-if c T b e) ≡ through (λ _ → outcome [] closed) (batchC b step [] T)
    by false e = refl
    by true  e = refl

  ----------------------------------------------------------------------
  -- 5. CALLERS

  -- What a caller has asked for in the end
  made-by : Step → {q : Question A} → Caller A → Saved q → History
  made-by step so-far          s = so-far
  made-by step (units k f)    s = units k (made-by step (f (now (step k s))) (step k s))
  made-by step pause           s = pause
  made-by step (pause-for d C) s = pause-for d (made-by step C s)
  made-by step close           s = close

  all-used : {X : Set} → (X → Reply A → X) → X → List (Reply A) → X
  all-used u x []       = x
  all-used u x (r ∷ rs) = all-used u (u x r) rs

  module _ {X : Set} (u : X → Reply A → X) (use : X → Reply A → (X → X × End) → X × End) (law : (x : X) (r : Reply A) (k : X → X × End) → use x r k ≡ k (u x r)) where

    used : X → Outcome → X × End
    used x (outcome rs e) = all-used u x rs , e

    CALLER : (step : Step) {c : Code} (C : Caller A) (x : X) (S : Session c) → drive use step C x S ≡ used x (follow step (made-by step C (held (at S))) S)
    CALLER step so-far          x S = refl
    CALLER step (units k f)    x S = trans (law x r _) (CALLER step (f r) (u x r) (grant step k S))
      where
      r = replied (grant step k S)
    CALLER step pause           x S = refl
    CALLER step (pause-for d C) x S = by (same-code (code T) d) refl
      where
      T = at S
      by : (b : Bool) (e : same-code (code T) d ≡ b) → drive-for use step C x T (open-if d T b e) ≡ used x (follow-for step (made-by step C (held T)) T (open-if d T b e))
      by false e = refl
      by true  e = CALLER step C x (session {c = d} T e)
    CALLER step close           x S = refl
