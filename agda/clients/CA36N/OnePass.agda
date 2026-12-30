{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36N, the part that runs: does a shared text of version 3 have CA35T's one form? CA35T's strict reader writes the text again and compares. This
-- test writes nothing. It goes once through the references, beside the places in their order:
--
--   * A number that was met before is a repeat, and nothing is looked at.
--   * The next number must be the next place, and that place must not have been met. Only then its key is made.
--   * In the end no place may be left.
--
-- After the first fault only the bounds matter, since a reference to no place is refused before the form is. The places that were met are
-- kept in CA11C's trie by CA35N's key, or in a list that is searched. The format, CA34T's reader and CA35T's modules are unchanged.
module CA36N.OnePass where

open import Agda.Builtin.Nat using (_==_ ; _<_)
open import Kics.Base
open import Kics.Runtime using (ID ; Decisions)
open import CA11C.Compressed using (Trie ; leaf ; put) renaming (at to looked-up)
open import CA13D.Arithmetic using (choose)
open import CA14C.Program using (map)
open import CA22B.Text using (Symbol)
open import CA32I.Saved using (Code ; Here ; same-plan)
import CA33I.Together as Several
open Several using (Bundle ; bundle ; header ; Spot ; Unfit)
open import CA34N.Restore using (same-run)
open import CA34T.Once using (Reference ; Shared ; Refusal ; unfit ; dangling ; resolved ; decode ; this-version)
open import CA35N.Right using (count)
open import CA35T.Canonical using (spot-key ; same-spot ; Fault ; refused ; other-form)

------------------------------------------------------------------------
-- 1. The places that were met

data How : Set where
  indexed scanned : How

Met : How → Set
Met indexed = Trie ⊤
Met scanned = List Spot

none-met : (how : How) → Met how
none-met indexed = leaf
none-met scanned = []

-- One more, or nothing if it was met
entered-at : Maybe ⊤ → ID → Trie ⊤ → Maybe (Trie ⊤)
entered-at (just _) k T = nothing
entered-at nothing  k T = just (put k tt T)

by-key : ID → Trie ⊤ → Maybe (Trie ⊤)
by-key k T = entered-at (looked-up T k) k T

among : Spot → List Spot → Bool
among z []       = false
among z (d ∷ ds) = choose (same-spot z d) true (among z ds)

enter : (how : How) → Spot → Met how → Maybe (Met how)
enter indexed z T = by-key (spot-key z) T
enter scanned z D = choose (among z D) nothing (just (z ∷ D))

------------------------------------------------------------------------
-- 2. One pass over the references

data Form : Set where
  in-form : Form
  another : Form
  nowhere : Nat → Form        -- a reference to this place, and there is none

-- There was a fault. `m` is the number of places. It isn't counted before that.
bounds : Nat → List Reference → Form
bounds m []             = another
bounds m (nothing ∷ is) = bounds m is
bounds m (just i ∷ is)  = choose (i < m) (bounds m is) (nowhere i)

module _ (how : How) (m : Nat) where

  -- `n` places were met, `zs` are the others.
  mutual

    walk : Nat → List Spot → Met how → List Reference → Form
    walk n zs      T (nothing ∷ is) = walk n zs T is
    walk n zs      T (just i ∷ is)  = if-earlier n zs T i is (i < n)
    walk n []      T []             = in-form
    walk n (_ ∷ _) T []             = another

    if-earlier : Nat → List Spot → Met how → Nat → List Reference → Bool → Form
    if-earlier n zs T i is true  = walk n zs T is
    if-earlier n zs T i is false = if-next n zs T i is (i == n)

    if-next : Nat → List Spot → Met how → Nat → List Reference → Bool → Form
    if-next n zs       T i is false = bounds m (just i ∷ is)
    if-next n []       T i is true  = nowhere i
    if-next n (z ∷ zs) T i is true  = if-new n zs is (enter how z T)

    if-new : Nat → List Spot → List Reference → Maybe (Met how) → Form
    if-new n zs is nothing   = bounds m is
    if-new n zs is (just T) = walk (suc n) zs T is

form-of : How → List Spot → List Reference → Form
form-of how zs is = walk how (count zs) 0 zs (none-met how) is

------------------------------------------------------------------------
-- 3. The strict reader with it. The header comes first, then the references, then the form.

module _ (how : How) (c : Code) (f : Nat) (δ : Decisions) {B : Set} (g : Maybe (Here c f δ) → B) where

  as-it-is : Refusal ⊎ List (Maybe B) → Fault ⊎ List (Maybe B)
  as-it-is (inl r)  = inl (refused r)
  as-it-is (inr ys) = inr ys

  answered : List (Maybe (Here c f δ)) → List Reference → Form → Fault ⊎ List (Maybe B)
  answered hs is (nowhere i) = inl (refused (dangling i))
  answered hs is another     = inl other-form
  answered hs is in-form     = as-it-is (resolved (map g hs) is)

  if-fit : List Spot → List Reference → Unfit ⊎ List (Maybe (Here c f δ)) → Fault ⊎ List (Maybe B)
  if-fit zs is (inl r)  = inl (refused (unfit r))
  if-fit zs is (inr hs) = answered hs is (form-of how zs is)

  of-shared : Maybe Shared → Fault ⊎ List (Maybe B)
  of-shared nothing                              = inl (refused (unfit Several.malformed))
  of-shared (just (bundle (header v d h ε) zs , is)) = if-fit zs is (Several.compared c f δ (v == this-version) (same-plan c d) (same-run f δ h ε) zs)

  strictly-once : List Symbol → Fault ⊎ List (Maybe B)
  strictly-once text = of-shared (decode text)
