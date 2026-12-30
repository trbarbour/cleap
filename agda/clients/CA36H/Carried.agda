{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36H, what computes: CA35D's test, carried along while the solves come in. CA35D's verdict goes through all pairs, triples
-- and groups of four neighbours each time it is made. Here only what is still open is kept, and only that is read again:
--
--   1. The pairs that have no answer yet, and the sum of the others. No triple is listed before all pairs have answers. So a pair that turns
--      out to be empty takes away all triples and groups of four with it before anybody looks at them.
--   2. Then the triples of neighbours that have no answer yet and the sum of the others, and the groups of four neighbours of which no three
--      are known to share nothing. If each three of one group share something, there is never a number.
--
-- An answer never gets lost, so nothing that was passed has to be read again. A look needn't come after each solve: it takes what
-- was carried from any earlier ledger. There are two ways to look:
--
--   * `glance` stops at the first triple and at the first group that are still open. That is enough to know whether there is a number.
--   * `sweep` goes through all that was open. Then what is left is exactly what is missing, and it can be counted.
--
-- The members are a list, so this can also be done for a part of a family. Nothing is solved here.
module CA36H.Carried where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA13D.Arithmetic using (choose)
open import CA13H.Language using (Var)
open import CA15C.Finite using (size)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (everyone)
open import CA30R.Ledger using (Ledger ; Limits)
open import CA30R.Spend using (Question ; pair ; triple)
open import CA31E.Resume using (unasked)
open import CA32P.Escape using (known ; exactly)
open import CA33D.Classes using (is-zero ; Reading ; reading ; read ; all-singles)
open import CA33F.Tail using (every)
open import CA35D.Triples

open import CA34H.Cliques using (names ; groups ; fours-in)

private variable
  n : Nat

-- Each two of these members, in the order of CA34H's groups
pairs-of : List (Var n) → List (Question n)
pairs-of []       = []
pairs-of (i ∷ ms) = every (λ m → pair m i) ms ++ pairs-of ms

data Carried (n : Nat) : Set where
  pairing : (ms : List (Var n)) (off on : Nat) (owed : List (Question n)) → Carried n        -- `off` is taken off in the end. `on` is added up.
  adding  : (off on : Nat) (owed : List (Question n)) (unsure : List (Four n)) → Carried n
  counted : Nat → Carried n
  never   : Four n → Carried n                                                               -- each three of them share something

data How : Set where
  glance sweep : How

-- What is known of three members
data Mark : Set where
  nothing-shared something-shared unknown : Mark

-- What that makes of four of them
data Judged : Set where
  covered open-yet too-close : Judged

data Fours (n : Nat) : Set where
  blocked : Four n → Fours n
  left    : List (Four n) → Fours n

triples-of : Four n → List (Question n)
triples-of (four m k j i) = triple k j i ∷ triple m j i ∷ triple m k i ∷ triple m k j ∷ []

module _ (ns : Family Nat n) (t : Ledger n) where

  -- This much, and the questions from the first one on that has no answer
  mutual

    skip : Nat → List (Question n) → Reading n
    skip v []       = reading v []
    skip v (q ∷ qs) = skip-if v q qs (unasked ns t q)

    skip-if : Nat → Question n → List (Question n) → Bool → Reading n
    skip-if v q qs true  = reading v (q ∷ qs)
    skip-if v q qs false = skip (v + known ns t q) qs

  -- This much more
  onto : Nat → Reading n → Reading n
  onto v (reading w qs) = reading (v + w) qs

  pass : How → Nat → List (Question n) → Reading n
  pass glance v qs = skip v qs
  pass sweep  v qs = onto v (read ns t qs)

  mark-if : (none : Bool) → Mark
  mark-if true  = nothing-shared
  mark-if false = something-shared

  mark : Question n → Mark
  mark q = choose (unasked ns t q) unknown (mark-if (is-zero (known ns t q)))

  -- `so-far` is what holds if the rest share something.
  mutual

    judged : (so-far : Judged) → List (Question n) → Judged
    judged so-far []       = so-far
    judged so-far (q ∷ qs) = judged-with so-far qs (mark q)

    judged-with : Judged → List (Question n) → Mark → Judged
    judged-with so-far qs nothing-shared   = covered
    judged-with so-far qs something-shared = judged so-far qs
    judged-with so-far qs unknown          = judged open-yet qs

  judge : Four n → Judged
  judge f = judged too-close (triples-of f)

  and-also : Four n → Fours n → Fours n
  and-also f (blocked g) = blocked g
  and-also f (left fs)   = left (f ∷ fs)

  mutual

    settle : How → List (Four n) → Fours n
    settle how []       = left []
    settle how (f ∷ fs) = settle-by how f fs (judge f)

    settle-by : How → Four n → List (Four n) → Judged → Fours n
    settle-by how    f fs covered   = settle how fs
    settle-by how    f fs too-close = blocked f
    settle-by glance f fs open-yet  = left (f ∷ fs)
    settle-by sweep  f fs open-yet  = and-also f (settle sweep fs)

  summed : (off : Nat) → Fours n → Reading n → Carried n
  summed off (blocked f)     _                   = never f
  summed off (left [])       (reading on [])     = counted (on - off)
  summed off (left [])       (reading on (q ∷ qs)) = adding off on (q ∷ qs) []
  summed off (left (f ∷ fs)) (reading on qs)     = adding off on qs (f ∷ fs)

  listed : How → (off on : Nat) → Groups 4 (Var n) → Carried n
  listed how off on g = summed off (settle how (fours-in g)) (pass how on (triples-in g))

  -- When all pairs have answers, the groups stay as they are.
  paired : How → (ms : List (Var n)) (on : Nat) → Reading n → Carried n
  paired how ms on (reading off (q ∷ qs)) = pairing ms off on (q ∷ qs)
  paired how ms on (reading off [])       = listed how off on (groups t 4 ms)

  looked : How → Carried n → Carried n
  looked how (pairing ms off on qs) = paired how ms on (pass how off qs)
  looked how (adding off on qs fs)  = summed off (settle how fs) (pass how on qs)
  looked how (counted u)            = counted u
  looked how (never f)              = never f

-- Before the first look. `singles` is what these members have one by one.
untouched-of : (singles : Nat) → List (Var n) → Carried n
untouched-of singles ms = pairing ms 0 singles (pairs-of ms)

untouched : Family Nat n → Carried n
untouched {n} ns = untouched-of (all-singles ns) (names (everyone n))

number-of : Carried n → Maybe Nat
number-of (pairing _ _ _ _) = nothing
number-of (adding _ _ _ _)  = nothing
number-of (counted u)       = just u
number-of (never _)         = nothing

-- How many pairs or triples have no answer yet. After a glance they may be fewer.
owing : Carried n → Nat
owing (pairing _ _ _ qs) = size qs
owing (adding _ _ qs _)  = size qs
owing (counted _)        = 0
owing (never _)          = 0

closed-with : Maybe Nat → Limits → Limits
closed-with (just u) k = exactly u
closed-with nothing  k = k

-- The fresh test for these members only. For all members it is CA35D's verdict.
verdict-of : (singles : Nat) → List (Var n) → Family Nat n → Ledger n → Verdict n
verdict-of singles ms ns t = from (groups t 4 ms)
  where
  from : Groups 4 (Var _) → Verdict _
  from g = decided singles (uncovered-in ns t g) (read ns t (pairs-in g)) (read ns t (triples-in g))

count-of : Verdict n → Maybe Nat
count-of (number-is u)   = just u
count-of (uncovered _ _) = nothing
count-of (lacking _ _)   = nothing
