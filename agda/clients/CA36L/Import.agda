{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36L, what computes, second part: answers from outside. `write` puts one answer in, unless the triple is there already. With the same
-- count it changes nothing, and another count is refused. `import-ledger` does this with all that an older ledger has stored, under
-- whatever order: one entry is made for each triple, or two entries are named that contradict each other. The pairs are taken as they are.

module CA36L.Import where

open import Kics.Base
open import CA13D.Arithmetic using (choose)
open import CA13H.Language using (Var)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each ; same)
open import CA30R.Ledger using (Cell ; cell ; low ; high ; thirds ; Ledger)
open import CA32P.Escape using (Order)
open import CA33F.Tail using (every)
open import CA36L.Entries

private variable
  m n : Nat

same-order : Order n → Order n → Bool
same-order (a , b , c) (d , e , f) = choose (same a d) (choose (same b e) (same c f) false) false

same-count : Nat → Nat → Bool
same-count zero    zero    = true
same-count zero    (suc _) = false
same-count (suc _) zero    = false
same-count (suc k) (suc l) = same-count k l

-- The count of this triple, whose members are in order
found : Order n → List (Told n) → Maybe Nat
found o []             = nothing
found o ((p , v) ∷ es) = choose (same-order o p) (just v) (found o es)

data Entered (n : Nat) : Set where
  entered : List (Told n) → Entered n
  clash   : (o : Order n) (here there : Nat) → Entered n     -- two counts for one triple

-- What was found for this triple decides.
enter-with : Order n → Nat → List (Told n) → Maybe Nat → Entered n
enter-with o v es nothing  = entered ((o , v) ∷ es)
enter-with o v es (just w) = choose (same-count v w) (entered es) (clash o v w)

enter : Told n → List (Told n) → Entered n
enter (o , v) es = enter-with (in-order o) v es (found (in-order o) es)

and-this : Told n → Entered n → Entered n
and-this e (entered es)  = enter e es
and-this e (clash o v w) = clash o v w

-- All of a list, the last one first
enter-all : List (Told n) → Entered n
enter-all []       = entered []
enter-all (e ∷ ts) = and-this e (enter-all ts)

------------------------------------------------------------------------
-- What a ledger has stored, cell by cell

of-cell : Var n → Var n → List (Var n × Nat) → List (Told n) → List (Told n)
of-cell b c []             rest = rest
of-cell b c ((a , v) ∷ ts) rest = ((a , b , c) , v) ∷ of-cell b c ts rest

of-row : Var n → (Var m → Var n) → Family (Cell n) m → List (Told n) → List (Told n)
of-row {m = zero}  b names _        rest = rest
of-row {m = suc m} b names (cs , c) rest = of-cell b (names (inl tt)) (thirds c) (of-row b (λ i → names (inr i)) cs rest)

of-rows : (Var m → Var n) → Family (Family (Cell n) n) m → List (Told n)
of-rows {m = zero}  names _        = []
of-rows {m = suc m} names (rs , r) = of-row (names (inl tt)) (λ c → c) r (of-rows (λ i → names (inr i)) rs)

stored-in : Ledger n → List (Told n)
stored-in = of-rows (λ b → b)

only-pairs : Ledger n → Ledger n
only-pairs = each (each (λ c → cell (low c) (high c) []))

data Imported (n : Nat) : Set where
  imported : Slim n → Imported n
  refused  : (o : Order n) (here there : Nat) → Imported n

from-entered : Ledger n → (rest since : Nat) → Entered n → Imported n
from-entered t r i (entered es)  = imported (slim (only-pairs t) (every file es) r i)
from-entered t r i (clash o v w) = refused o v w

import-ledger : Ledger n → (rest since : Nat) → Imported n
import-ledger t r i = from-entered t r i (enter-all (stored-in t))

-- One answer from outside
data Written (n : Nat) : Set where
  written : Slim n → Written n
  against : (o : Order n) (here there : Nat) → Written n

from-entered-with : Slim n → Entered n → Written n
from-entered-with s (entered es)  = written (slim (pairs s) (every file es) (rest s) (since s))
from-entered-with s (clash o v w) = against o v w

write : Slim n → Order n → Nat → Written n
write s o v = from-entered-with s (enter (o , v) (entries s))
