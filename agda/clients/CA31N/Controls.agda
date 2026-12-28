{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31N, closed cases with results written by hand. The second trees are CA27M's `second`,
-- with the keys `c` and `y` in five nodes, and `other`, with one key in three nodes.
module CA31N.Controls where

open import Kics.Base
open import Kics.Bag using (Discrete ; yes ; no)
open import Kics.Runtime
open import CA23R.Routes using (going-on)
open import CA27M.Controls using (c ; d ; second ; in-each-other ; all-eleven)
open import CA29M.Scoped using (Event ; has-keys ; made ; released ; only)
open import CA30N.Controls using (notes ; only-accounts ; in-list)
open import CA30N.Session using (Known-keys)
open import CA31N.Shelf

data Name : Set where
  first-name other-name : Name

same-name : Discrete Name
same-name first-name first-name = yes refl
same-name other-name other-name = yes refl
same-name first-name other-name = no λ ()
same-name other-name first-name = no λ ()

other : Tree Nat
other = choice d (ret 20) (ret 21)

tree-of : Name → Tree Nat
tree-of first-name = second
tree-of other-name = other

-- What a sequence did: hit or not, visits for keys, and the summaries and keys that are left
module For (m : Limits) where
  open Calls {A = Nat} same-name tree-of (going-on ret) m public

  did : List Call → List (Bool × Nat × Nat × Nat)
  did cs = go (session cs [])
    where
    go : List (Reply × Shelf) → List (Bool × Nat × Nat × Nat)
    go []             = []
    go ((r , S) ∷ rs) = (Reply.from-shelf r , Reply.prepared r , count S , all-keys-on S) ∷ go rs

  results : List Call → List (List (Nat × Nat) × Status)
  results cs = go (session cs [])
    where
    go : List (Reply × Shelf) → List (List (Nat × Nat) × Status)
    go []             = []
    go ((r , _) ∷ rs) = in-list (only (Reply.stream r)) ∷ go rs

  accounts : List Call → List (List (Event ⊥))
  accounts cs = go (session cs [])
    where
    go : List (Reply × Shelf) → List (List (Event ⊥))
    go []             = []
    go ((r , _) ∷ rs) = only-accounts (notes (Reply.stream r)) ∷ go rs

  -- Places and work for everything, and the same first tree each time
  asks : Prepare → Name → Nat → Decisions → Call
  asks p l n δ = call (label l n δ) 9 99 p in-each-other

  -- `first-name` as it is
  a-call : Prepare → Call
  a-call p = asks p first-name 9 []

open For

roomy : Limits
roomy = limits 9 99

------------------------------------------------------------------------
-- 1. The second call finds the keys that the first one left. Its own work has no keys then.

reused : did roomy (a-call roomy (at-once 5) ∷ a-call roomy (at-once 5) ∷ []) ≡ (false , 5 , 1 , 2) ∷ (true , 0 , 1 , 2) ∷ []
reused = refl

reused-later : did roomy (a-call roomy (for-later 5) ∷ a-call roomy nothing-kept ∷ []) ≡ (false , 5 , 1 , 2) ∷ (true , 0 , 1 , 2) ∷ []
reused-later = refl

-- `for-later` answers as CA30N's client alone: its own five visits for keys come at the second success.
-- The next call has its first record at the first success.
its-own-work : accounts roomy (a-call roomy (for-later 5) ∷ a-call roomy nothing-kept ∷ [])
  ≡ (has-keys 5 ∷ made 2 4 ∷ released 2 ∷ made 1 2 ∷ released 1 ∷ made 3 5 ∷ released 3 ∷ [])
  ∷ (made 3 5 ∷ made 2 4 ∷ released 2 ∷ made 1 2 ∷ released 1 ∷ released 3 ∷ []) ∷ []
its-own-work = refl

same-results : results roomy (a-call roomy (for-later 5) ∷ a-call roomy nothing-kept ∷ []) ≡ (all-eleven , exhausted) ∷ (all-eleven , exhausted) ∷ []
same-results = refl

-- One visit too few: all four are gone, and nothing is kept.
too-dear : did roomy (a-call roomy (at-once 4) ∷ a-call roomy (at-once 4) ∷ []) ≡ (false , 4 , 0 , 0) ∷ (false , 4 , 0 , 0) ∷ []
too-dear = refl

------------------------------------------------------------------------
-- 2. THE SAME NAME, and another decision or other fuel. Neither finds the first summary.

another-decision : did roomy (a-call roomy (at-once 9) ∷ asks roomy (at-once 9) first-name 9 ((c , true) ∷ []) ∷ a-call roomy (at-once 9) ∷ []) ≡ (false , 5 , 1 , 2) ∷ (false , 2 , 2 , 3) ∷ (true , 0 , 2 , 3) ∷ []
another-decision = refl

opposite : results roomy (asks roomy (at-once 9) first-name 9 ((c , true) ∷ []) ∷ a-call roomy (at-once 9) ∷ []) ≡ ((0 , 12) ∷ (3 , 12) ∷ (9 , 12) ∷ [] , exhausted) ∷ (all-eleven , exhausted) ∷ []
opposite = refl

------------------------------------------------------------------------
-- 3. The limits. Three keys need three places on the shelf, and the one used last stays.

two-names : (m : Limits) → List (Call m)
two-names m = asks m (at-once 9) first-name 9 [] ∷ asks m (at-once 9) other-name 9 [] ∷ asks m (at-once 9) first-name 9 [] ∷ []

both-kept : did (limits 2 3) (two-names (limits 2 3)) ≡ (false , 5 , 1 , 2) ∷ (false , 3 , 2 , 3) ∷ (true , 0 , 2 , 3) ∷ []
both-kept = refl

-- Room for two keys, or for one summary: the other name drives the first one out.
driven-out : (did (limits 2 2) (two-names (limits 2 2)) ≡ (false , 5 , 1 , 2) ∷ (false , 3 , 1 , 1) ∷ (false , 5 , 1 , 2) ∷ [])
           × (did (limits 1 9) (two-names (limits 1 9)) ≡ (false , 5 , 1 , 2) ∷ (false , 3 , 1 , 1) ∷ (false , 5 , 1 , 2) ∷ [])
driven-out = refl , refl

-- A summary that is too large is never kept, and drives nothing out.
too-large : did (limits 2 1) (asks (limits 2 1) (at-once 9) other-name 9 [] ∷ asks (limits 2 1) (at-once 9) first-name 9 [] ∷ asks (limits 2 1) (at-once 9) other-name 9 [] ∷ [])
          ≡ (false , 3 , 1 , 1) ∷ (false , 5 , 1 , 1) ∷ (true , 0 , 1 , 1) ∷ []
too-large = refl

-- No capacity: nothing is kept, and the results are the same.
no-capacity : (did (limits 0 99) (two-names (limits 0 99)) ≡ (false , 5 , 0 , 0) ∷ (false , 3 , 0 , 0) ∷ (false , 5 , 0 , 0) ∷ [])
            × (did (limits 9 0) (two-names (limits 9 0)) ≡ (false , 5 , 0 , 0) ∷ (false , 3 , 0 , 0) ∷ (false , 5 , 0 , 0) ∷ [])
            × (results (limits 0 99) (two-names (limits 0 99)) ≡ results roomy (two-names roomy))
no-capacity = refl , refl , refl
