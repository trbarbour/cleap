{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31N, a shelf of summaries for a sequence of products whose second trees have names. A
-- summary is what CA30N's client finds out about a second tree: the part that the fuel can
-- reach, and its keys. It is kept under the name, the FUEL and the caller's DECISIONS, and its
-- type says that it belongs to them. The shelf has two limits of its own: how many summaries,
-- and how many keys in all of them. Each call has its places and its work as before, and a
-- third amount of work that finds keys for the shelf. The theorems are in `ShelfRight`.
module CA31N.Shelf where

open import Agda.Builtin.Nat using (_-_)
open import Kics.Base
open import Kics.Bag using (Dec ; yes ; no ; Discrete ; _≟_ ; cong)
open import Kics.Runtime
open import CA13A.Stream using (Stream)
open import CA23R.Serve using (Going)
open import CA28M.Work using (Paid)
open import CA29M.Scoped using (Event)
open import CA30N.Session using (Known-keys ; find-keys ; carried-on)

------------------------------------------------------------------------
-- 1. Equality of decisions, in their order

both-the-same : {A B : Set} → Discrete A → Discrete B → Discrete (A × B)
both-the-same a b (x , y) (x′ , y′) with a x x′ | b y y′
... | yes refl | yes refl = yes refl
... | no f     | _        = no λ e → f (cong fst e)
... | yes _    | no f     = no λ e → f (cong snd e)

private
  same-side : Discrete Bool
  same-side true  true  = yes refl
  same-side false false = yes refl
  same-side true  false = no λ ()
  same-side false true  = no λ ()

  -- The first argument is what an empty list would give.
  its-head : {A : Set} → A → List A → A
  its-head x []      = x
  its-head _ (x ∷ _) = x

  its-tail : {A : Set} → List A → List A
  its-tail []       = []
  its-tail (_ ∷ xs) = xs

  all-the-same : {A : Set} → Discrete A → Discrete (List A)
  all-the-same a []       []       = yes refl
  all-the-same a []       (_ ∷ _)  = no λ ()
  all-the-same a (_ ∷ _)  []       = no λ ()
  all-the-same a (x ∷ xs) (y ∷ ys) with a x y | all-the-same a xs ys
  ... | yes refl | yes refl = yes refl
  ... | no f     | _        = no λ e → f (cong (its-head x) e)
  ... | yes _    | no f     = no λ e → f (cong its-tail e)

same-decisions : Discrete Decisions
same-decisions = all-the-same (both-the-same (all-the-same same-side) same-side)

------------------------------------------------------------------------
-- 2. The shelf, for names `L` that mean trees

count : {A : Set} → List A → Nat
count []       = 0
count (_ ∷ xs) = suc (count xs)

record Limits : Set where
  constructor limits
  field
    most : Nat      -- summaries
    room : Nat      -- keys, in all of them

-- `y` if `x` is at most `y`, with what is left
less-or-not : (x y : Nat) → Maybe Nat
less-or-not zero    y       = just y
less-or-not (suc x) zero    = nothing
less-or-not (suc x) (suc y) = less-or-not x y

module Shelves {L B : Set} (same? : Discrete L) (tree-of : L → Tree B) where

  -- What a summary is for
  record Label : Set where
    constructor label
    field
      name : L
      fuel : Nat
      made : Decisions

  Keys-for : Label → Set
  Keys-for (label l n δ) = Known-keys n δ (tree-of l)

  record Summary : Set where
    constructor summary
    field
      about : Label
      keys  : Keys-for about

  its-size : Summary → Nat
  its-size s = count (Known-keys.its-keys (Summary.keys s))

  -- The one that was used last comes first.
  Shelf : Set
  Shelf = List Summary

  all-keys-on : Shelf → Nat
  all-keys-on []      = 0
  all-keys-on (s ∷ S) = its-size s + all-keys-on S

  -- Two labels are the same if all three parts are. The name goes first.
  same-label : Discrete Label
  same-label (label l n δ) (label l′ n′ δ′) with same? l l′ | n ≟ n′ | same-decisions δ δ′
  ... | yes refl | yes refl | yes refl = yes refl
  ... | no f     | _        | _        = no λ e → f (cong Label.name e)
  ... | yes _    | no f     | _        = no λ e → f (cong Label.fuel e)
  ... | yes _    | yes _    | no f     = no λ e → f (cong Label.made e)

  -- The summary with this label, and the shelf without it
  take-out : (x : Label) → Shelf → Maybe (Keys-for x) × Shelf
  is-it    : {x y : Label} → Dec (y ≡ x) → Keys-for y → Shelf → Maybe (Keys-for x) × Shelf
  take-out x []                = nothing , []
  take-out x (summary y k ∷ S) = is-it (same-label y x) k S
  is-it         (yes refl) k S = just k , S
  is-it {x} {y} (no _)     k S = shareᴸ (take-out x S) λ r → fst r , summary y k ∷ snd r

  look : (x : Label) → Shelf → Maybe (Keys-for x)
  look x S = fst (take-out x S)

  -- From the front, whatever still fits. A summary that is too large by itself is never kept,
  -- and it doesn't drive out the others.
  trim    : (most room : Nat) → Shelf → Shelf
  keeping : Maybe Nat → (most room : Nat) → Summary → Shelf → Shelf
  trim zero       room S       = []
  trim (suc most) room []      = []
  trim (suc most) room (s ∷ S) = keeping (less-or-not (its-size s) room) most room s S
  keeping (just left) most room s S = s ∷ trim most left S
  keeping nothing     most room s S = trim (suc most) room S

  put : Limits → (x : Label) → Keys-for x → Shelf → Shelf
  put (limits most room) x k S = trim most room (summary x k ∷ S)

------------------------------------------------------------------------
-- 3. A call, and a sequence of them

-- What a call does if its summary isn't on the shelf. Work for keys is no part of the call's.
data Prepare : Set where
  nothing-kept : Prepare                  -- the call is CA30N's: it buys keys at its second success, for itself
  at-once      : (work : Nat) → Prepare   -- find the keys before the first pair, and use them
  for-later    : (work : Nat) → Prepare   -- answer as `nothing-kept`, and find them for the next calls

module Calls {L A B C : Set} (same? : Discrete L) (tree-of : L → Tree B) (go : Going A B C) (m : Limits) where
  open Shelves same? tree-of public

  record Call : Set where
    constructor call
    field
      about          : Label
      places work    : Nat          -- for the records of this call, and its visits
      prepare        : Prepare
      first-tree     : Tree A

  record Reply : Set where
    constructor reply
    field
      from-shelf : Bool
      prepared   : Nat               -- visits for keys, besides the call's own
      stream     : Stream (Event C)

  serve-with : (c : Call) → Maybe (Keys-for (Call.about c)) → Stream (Event C)
  serve-with (call (label l n δ) places work _ t) k = carried-on places work n δ (tree-of l) go k t

  -- The keys of a label, for work, and the visits that they took
  paid-for : {X : Set} → Nat → Paid X → Maybe X × Nat
  paid-for w (just (k , left)) = just k , w - left
  paid-for w nothing           = nothing , w

  bought : (x : Label) → Nat → Maybe (Keys-for x) × Nat
  bought (label l n δ) w = paid-for w (find-keys w n δ (tree-of l))

  add : (x : Label) → Maybe (Keys-for x) → Shelf → Shelf
  add x (just k) S = put m x k S
  add x nothing  S = S

  missed : (c : Call) → Prepare → Shelf → Reply × Shelf
  missed c nothing-kept  S = reply false 0 (serve-with c nothing) , S
  missed c (at-once w)   S = shareᴸ (bought (Call.about c) w) λ b → reply false (snd b) (serve-with c (fst b)) , add (Call.about c) (fst b) S
  missed c (for-later w) S = shareᴸ (bought (Call.about c) w) λ b → reply false (snd b) (serve-with c nothing) , add (Call.about c) (fst b) S

  -- A summary that is used goes to the front.
  served : (c : Call) → Maybe (Keys-for (Call.about c)) × Shelf → Shelf → Reply × Shelf
  served c (just k  , S′) S = reply true 0 (serve-with c (just k)) , summary (Call.about c) k ∷ S′
  served c (nothing , _)  S = missed c (Call.prepare c) S

  one-call : Call → Shelf → Reply × Shelf
  one-call c S = served c (take-out (Call.about c) S) S

  -- Every reply with the shelf after it
  session : List Call → Shelf → List (Reply × Shelf)
  session []       S = []
  session (c ∷ cs) S = shareᴸ (one-call c S) λ r → r ∷ session cs (snd r)
