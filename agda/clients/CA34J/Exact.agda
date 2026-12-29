{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34J, the theorems, for all questions, tickets, steps, owners and commands. A refused command changes nothing
-- and an accepted one uses its handle up (2), for ever (3). The accepted commands are one history of CA33J, with its
-- replies and its end (4), and the units are counted once each (5). What `threaded` threads is the premise: an earlier owner can be used again (6).
module CA34J.Exact where

open import Kics.Base
open import Agda.Builtin.Nat using (_==_)
open import Kics.Bag using (sym ; trans ; cong)
open import CA29J.Ask
open import CA30J.Exact using (same-means)
open import CA30J.Tied
open import CA31J.Batch
open import CA33J.Session
open import CA34J.Owner

------------------------------------------------------------------------
-- 1. Numbers

private
  own : (n : Nat) → (n == n) ≡ true
  own zero    = refl
  own (suc n) = own n

  later-differs : (n k : Nat) → (n == suc n + k) ≡ false
  later-differs zero    k = refl
  later-differs (suc n) k = later-differs n k

  +-zero : (n : Nat) → n ≡ n + 0
  +-zero zero    = refl
  +-zero (suc n) = cong suc (+-zero n)

  +-later : (n k : Nat) → suc n + k ≡ n + suc k
  +-later zero    k = refl
  +-later (suc n) k = cong suc (+-later n k)

  +-joined : (n k j : Nat) → (n + k) + j ≡ n + (k + j)
  +-joined zero    k j = refl
  +-joined (suc n) k j = cong suc (+-joined n k j)

  never : (b : Bool) → (b && false) ≡ false
  never true  = refl
  never false = refl

  same-number : (a b : Nat) → (a == b) ≡ true → a ≡ b
  same-number zero    zero    e = refl
  same-number (suc a) (suc b) e = cong suc (same-number a b e)
  same-number zero    (suc b) ()
  same-number (suc a) zero    ()

  both-true : (a b : Bool) → (a && b) ≡ true → (a ≡ true) × (b ≡ true)
  both-true true  b e = refl , e
  both-true false b ()

module Exactly {A : Set} (means : Code → Maybe (Question A)) where
  open Desk means
  open Sessions means
  open Owners means

  accepted? : Answer → Bool
  accepted? (done _)    = true
  accepted? (refused _) = false

  count : List Answer → Nat
  count []               = 0
  count (done _ ∷ rs)    = suc (count rs)
  count (refused _ ∷ rs) = count rs

  ----------------------------------------------------------------------
  -- 2. ONE COMMAND: it is refused and the owner is the same, or its handle was the current one, and that is used up.

  data Fate (C : Command) (O : Owner) : Answer × Owner → Set where
    kept  : (w : Why) → Fate C O (refused w , O)
    moved : via C ≡ current O → (s : Said) (H : Holding) → Fate C O (done s , owner (number O) (suc (turn O)) H)

  is-current : (h : Handle) (O : Owner) → current? h O ≡ true → h ≡ current O
  is-current h O e = by (both-true _ _ e)
    where
    by : ((desk h == number O) ≡ true) × ((serial h == turn O) ≡ true) → h ≡ current O
    by (x , y) = trans (cong (λ d → handle d (serial h)) (same-number _ _ x)) (cong (handle (number O)) (same-number _ _ y))

  FATE : (step : Step) (C : Command) (O : Owner) → Fate C O (serve step C O)
  FATE step C O = by (current? (via C) O) refl
    where
    settles : (m : Met) → via C ≡ current O → Fate C O (settled O m)
    settles (met say H) e = moved e _ H
    settles (not w)     e = kept w
    by : (b : Bool) → current? (via C) O ≡ b → Fate C O (serve-if b step (act C) O)
    by true  e = settles (meet step (act C) (holds O)) (is-current (via C) O e)
    by false e = kept _

  refused-keeps : (step : Step) (C : Command) (O : Owner) → accepted? (fst (serve step C O)) ≡ false → snd (serve step C O) ≡ O
  refused-keeps step C O = by (FATE step C O)
    where
    by : {p : Answer × Owner} → Fate C O p → accepted? (fst p) ≡ false → snd p ≡ O
    by (kept w)      _ = refl
    by (moved _ _ _) ()

  -- The current handle is the current one, so a right act isn't refused because of it.
  own-handle : (O : Owner) → current? (current O) O ≡ true
  own-handle O = trans (cong (λ b → b && (turn O == turn O)) (own (number O))) (own (turn O))

  -- A FAILED OPENING grants nothing and leaves the owner as it was, whatever the handle is.
  failed-opening : (step : Step) (d : Code) (h : Handle) (n t : Nat) (T : Ticket) → (code T ≡ d → ⊥)
                 → Σ Why λ w → serve step (command h (open-for d)) (owner n t (waiting T)) ≡ (refused w , owner n t (waiting T))
  failed-opening step d h n t T no = by (current? h O)
    where
    O = owner n t (waiting T)
    not-open-for : (b : Bool) (e : same-code (code T) d ≡ b) → met-by (open-if d T b e) ≡ not another-question
    not-open-for true  e = ⊥-elim (no (same-means (code T) d e))
    not-open-for false e = refl
    by : (b : Bool) → Σ Why λ w → serve-if b step (open-for d) O ≡ (refused w , O)
    by true  = another-question , cong (settled O) (not-open-for _ refl)
    by false = not-current , refl

  ----------------------------------------------------------------------
  -- 3. ONLY ONCE. The turn is the number of accepted commands, so a handle that was used up never comes back.

  turns : (step : Step) (Cs : List Command) (O : Owner) → (number (snd (threaded step Cs O)) ≡ number O) × (turn (snd (threaded step Cs O)) ≡ turn O + count (fst (threaded step Cs O)))
  turns step []       O = refl , +-zero (turn O)
  turns step (C ∷ Cs) O = by (FATE step C O)
    where
    by : {p : Answer × Owner} → Fate C O p → (number (snd (threaded step Cs (snd p))) ≡ number O) × (turn (snd (threaded step Cs (snd p))) ≡ turn O + count (fst p ∷ fst (threaded step Cs (snd p))))
    by (kept w)      = turns step Cs O
    by (moved _ _ H) = fst later , trans (snd later) (+-later (turn O) _)
      where
      later = turns step Cs (owner (number O) (suc (turn O)) H)

  -- C was accepted. Whatever is delivered in between, C is refused if it is delivered again, and changes nothing.
  ONLY-ONCE : (step : Step) (C : Command) (O : Owner) → accepted? (fst (serve step C O)) ≡ true → (Cs : List Command)
            → Σ Why λ w → serve step C (snd (threaded step Cs (snd (serve step C O)))) ≡ (refused w , snd (threaded step Cs (snd (serve step C O))))
  ONLY-ONCE step C O yes Cs = by (FATE step C O) yes
    where
    by : {p : Answer × Owner} → Fate C O p → accepted? (fst p) ≡ true → Σ Why λ w → serve step C (snd (threaded step Cs (snd p))) ≡ (refused w , snd (threaded step Cs (snd p)))
    by (kept w)      ()
    by (moved e s H) _ = why-not (holds later) , cong (λ b → serve-if b step (act C) later) used-up
      where
      next  = owner (number O) (suc (turn O)) H
      later = snd (threaded step Cs next)
      used-up : current? (via C) later ≡ false
      used-up = trans (cong (λ h → current? h later) e)
                  (trans (cong ((number O == number later) &&_) (trans (cong (turn O ==_) (snd (turns step Cs next))) (later-differs (turn O) _)))
                    (never (number O == number later)))

  ----------------------------------------------------------------------
  -- 4. THE ACCEPTED COMMANDS ARE ONE HISTORY of CA33J. Refused ones don't show in it.

  taken : Answer → Act → List Act → List Act
  taken (done _)    a as = a ∷ as
  taken (refused _) a as = as

  accepts : Step → List Command → Owner → List Act
  accepts step []       O = []
  accepts step (C ∷ Cs) O = taken (fst (serve step C O)) (act C) (accepts step Cs (snd (serve step C O)))

  -- Accepted acts as a history, for an open session and for a ticket that waits. Two cases never come up.
  told behind : List Act → History
  told []                = so-far
  told (open-for d ∷ as) = pause-for d (told as)
  told (units k ∷ as)    = units k (told as)
  told (pause ∷ as)      = behind as
  told (close ∷ as)      = close
  behind []                = pause
  behind (open-for d ∷ as) = pause-for d (told as)
  behind (units k ∷ as)    = behind as
  behind (pause ∷ as)      = behind as
  behind (close ∷ as)      = close

  heard : List Answer → List (Reply A)
  heard []                        = []
  heard (done (answered r _) ∷ rs) = r ∷ heard rs
  heard (done (open-now _) ∷ rs)  = heard rs
  heard (done (paused _) ∷ rs)    = heard rs
  heard (done closed ∷ rs)        = heard rs
  heard (refused _ ∷ rs)          = heard rs

  ended : Holding → End
  ended (waiting T) = waiting T
  ended (in-use S)  = still (at S)
  ended over        = closed

  what-came : List Answer × Owner → Outcome
  what-came p = outcome (heard (fst p)) (ended (holds (snd p)))

  -- After closing nothing is accepted.
  nothing-more : (step : Step) (Cs : List Command) (n t : Nat) → what-came (threaded step Cs (owner n t over)) ≡ outcome [] closed
  nothing-more step []       n t = refl
  nothing-more step (C ∷ Cs) n t = by (current? (via C) (owner n t over))
    where
    p : Bool → Answer × Owner
    p b = serve-if b step (act C) (owner n t over)
    by : (b : Bool) → what-came ((fst (p b) ∷ fst (threaded step Cs (snd (p b)))) , snd (threaded step Cs (snd (p b)))) ≡ outcome [] closed
    by true  = nothing-more step Cs n t
    by false = nothing-more step Cs n t

  while-open : (step : Step) (Cs : List Command) (n t : Nat) {c : Code} (S : Session c)
             → follow step (told (accepts step Cs (owner n t (in-use S)))) S ≡ what-came (threaded step Cs (owner n t (in-use S)))
  while-waiting : (step : Step) (Cs : List Command) (n t : Nat) {c : Code} (S : Session c)
                → follow step (behind (accepts step Cs (owner n t (waiting (at S))))) S ≡ what-came (threaded step Cs (owner n t (waiting (at S))))

  while-open step []                n t S = refl
  while-open step (command h a ∷ Cs) n t S = by (current? h O) a
    where
    O = owner n t (in-use S)
    p : Bool → Act → Answer × Owner
    p b a = serve-if b step a O
    by : (b : Bool) (a : Act) → follow step (told (taken (fst (p b a)) a (accepts step Cs (snd (p b a))))) S ≡ what-came ((fst (p b a) ∷ fst (threaded step Cs (snd (p b a)))) , snd (threaded step Cs (snd (p b a))))
    by false a            = while-open step Cs n t S
    by true  (open-for d) = while-open step Cs n t S
    by true  (units k)    = cong (noting (replied (grant step k S))) (while-open step Cs n (suc t) (grant step k S))
    by true  pause        = while-waiting step Cs n (suc t) S
    by true  close        = sym (nothing-more step Cs n (suc t))

  while-waiting step []                n t S = refl
  while-waiting step (command h a ∷ Cs) n t S = by (current? h O) a
    where
    T = at S
    O = owner n t (waiting T)
    p : Bool → Act → Answer × Owner
    p b a = serve-if b step a O
    Right : Act → Answer × Owner → Set
    Right a p = follow step (behind (taken (fst p) a (accepts step Cs (snd p)))) S ≡ what-came ((fst p ∷ fst (threaded step Cs (snd p))) , snd (threaded step Cs (snd p)))
    opening : (d : Code) (m : Maybe (Session d)) → opened d T ≡ m → Right (open-for d) (settled O (met-by m))
    opening d nothing   e = while-waiting step Cs n t S
    opening d (just S′) e = trans (cong (follow-for step (told (accepts step Cs (owner n (suc t) (in-use S′)))) T) e) (while-open step Cs n (suc t) S′)
    by : (b : Bool) (a : Act) → Right a (p b a)
    by false a            = while-waiting step Cs n t S
    by true  (open-for d) = opening d (opened d T) refl
    by true  (units k)    = while-waiting step Cs n t S
    by true  pause        = while-waiting step Cs n t S
    by true  close        = sym (nothing-more step Cs n (suc t))

  private
    own-code : (c : Code) → same-code c c ≡ true
    own-code []       = refl
    own-code (a ∷ as) = trans (cong (λ b → same-if b as as) (own a)) (own-code as)

  -- From the beginning: a history that starts with the ticket waiting
  ONE-HISTORY : (step : Step) (Cs : List Command) (n : Nat) (T : Ticket)
              → what-came (threaded step Cs (fresh n T)) ≡ follow step (behind (accepts step Cs (fresh n T))) (session {c = code T} T (own-code (code T)))
  ONE-HISTORY step Cs n T = sym (while-waiting step Cs n 0 (session {c = code T} T (own-code (code T))))

  ----------------------------------------------------------------------
  -- 5. EACH ACCEPTED DEMAND COUNTS ONCE, for a step that notes the units it was given

  asked-in : List Act → Nat
  asked-in []                = 0
  asked-in (units k ∷ as)    = k + asked-in as
  asked-in (open-for _ ∷ as) = asked-in as
  asked-in (pause ∷ as)      = asked-in as
  asked-in (close ∷ as)      = asked-in as

  -- The ticket in there was granted so many units
  Has : Nat → Holding → Set
  Has u (waiting T) = granted (held T) ≡ u
  Has u (in-use S)  = granted (held (at S)) ≡ u
  Has u over        = ⊤

  TOTAL : (step : Step) → ({q : Question A} (k : Nat) (s : Saved q) → granted (step k s) ≡ granted s + k)
        → (Cs : List Command) (O : Owner) (u : Nat) → Has u (holds O) → Has (u + asked-in (accepts step Cs O)) (holds (snd (threaded step Cs O)))
  TOTAL step law [] O u h = has (holds O) h
    where
    has : (H : Holding) → Has u H → Has (u + 0) H
    has (waiting T) h = trans h (+-zero u)
    has (in-use S)  h = trans h (+-zero u)
    has over        h = tt
  TOTAL step law (command h₀ a ∷ Cs) (owner n t H) u h = by (current? h₀ (owner n t H)) a H h
    where
    After : Act → Answer × Owner → Set
    After a p = Has (u + asked-in (taken (fst p) a (accepts step Cs (snd p)))) (holds (snd (threaded step Cs (snd p))))
    opening : (d : Code) (T : Ticket) → Has u (waiting T) → (b : Bool) (e : same-code (code T) d ≡ b) → After (open-for d) (settled (owner n t (waiting T)) (met-by (open-if d T b e)))
    opening d T h true  e = TOTAL step law Cs (owner n (suc t) (in-use (session {c = d} T e))) u h
    opening d T h false e = TOTAL step law Cs (owner n t (waiting T)) u h
    by : (b : Bool) (a : Act) (H : Holding) → Has u H → After a (serve-if b step a (owner n t H))
    by false a            H           h = TOTAL step law Cs (owner n t H) u h
    by true  a            over        h = TOTAL step law Cs (owner n t over) u h
    by true  (open-for d) (waiting T) h = opening d T h _ refl
    by true  (units k)    (waiting T) h = TOTAL step law Cs (owner n t (waiting T)) u h
    by true  pause        (waiting T) h = TOTAL step law Cs (owner n t (waiting T)) u h
    by true  close        (waiting T) h = TOTAL step law Cs (owner n (suc t) over) u tt
    by true  (open-for d) (in-use S)  h = TOTAL step law Cs (owner n t (in-use S)) u h
    by true  (units k)    (in-use S)  h = subst-has (+-joined u k _) (TOTAL step law Cs O′ (u + k) (trans (law k (held (at S))) (cong (_+ k) h)))
      where
      O′ = owner n (suc t) (in-use (grant step k S))
      subst-has : {v w : Nat} {H : Holding} → v ≡ w → Has v H → Has w H
      subst-has {H = waiting T} e h = trans h e
      subst-has {H = in-use S}  e h = trans h e
      subst-has {H = over}      e h = tt
    by true  pause        (in-use S)  h = TOTAL step law Cs (owner n (suc t) (waiting (at S))) u h
    by true  close        (in-use S)  h = TOTAL step law Cs (owner n (suc t) over) u tt

  ----------------------------------------------------------------------
  -- 6. THE PREMISE. An owner is a value. Whoever still has it can use its handle again, and both grants are accepted.

  FORK : (step : Step) (n t k j : Nat) {c : Code} (S : Session c) → let O = owner n t (in-use S) in
         (serve step (command (current O) (units k)) O ≡ (done (answered (replied (grant step k S)) (handle n (suc t))) , owner n (suc t) (in-use (grant step k S))))
       × (serve step (command (current O) (units j)) O ≡ (done (answered (replied (grant step j S)) (handle n (suc t))) , owner n (suc t) (in-use (grant step j S))))
  FORK step n t k j S = by k , by j
    where
    O = owner n t (in-use S)
    by : (k : Nat) → serve step (command (current O) (units k)) O ≡ (done (answered (replied (grant step k S)) (handle n (suc t))) , owner n (suc t) (in-use (grant step k S)))
    by k = cong (λ b → serve-if b step (units k) O) (own-handle O)

  -- After that, the handles of one side are good at the other side too: they are the same.
  handles-cross : (n t : Nat) (H K : Holding) → current (owner n t H) ≡ current (owner n t K)
  handles-cross n t H K = refl

  ----------------------------------------------------------------------
  -- 7. CLIENTS who see the answers send one of the lists

  sent : Step → Client → Owner → List Command
  sent step enough     O = []
  sent step (send C f) O = C ∷ sent step (f (fst (serve step C O))) (snd (serve step C O))

  all-used : {X : Set} → (X → Answer → X) → X → List Answer → X
  all-used u x []       = x
  all-used u x (r ∷ rs) = all-used u (u x r) rs

  CLIENT : {X : Set} (u : X → Answer → X) (use : X → Answer → (X → X × Owner) → X × Owner) → ((x : X) (r : Answer) (k : X → X × Owner) → use x r k ≡ k (u x r))
         → (step : Step) (P : Client) (x : X) (O : Owner) → talk use step P x O ≡ (all-used u x (fst (threaded step (sent step P O) O)) , snd (threaded step (sent step P O) O))
  CLIENT u use law step enough     x O = refl
  CLIENT u use law step (send C f) x O = trans (law x r _) (CLIENT u use law step (f r) (u x r) (snd (serve step C O)))
    where
    r = fst (serve step C O)
