{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32N, CA31N's shelf with a third limit: the nodes of the kept trees. A summary holds the
-- part of its tree that the fuel can reach, and that part can be much larger than its keys.
--
--   1. The size is what the visits for the keys were paid with. So nothing is walked to measure it.
--   2. A summary that is only promised (`for-later`) is charged all that was promised for it, in
--      nodes and in keys, and it can't need more. Whether it fits is known without its tree.
--   3. Promised keys are looked for in a step of its own, `settle`, and in no call.
--   4. Each summary is charged in full, although two of them may share parts.
--
-- The theorems are in `ShelfRight`.
module CA32N.Shelf where

open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Base
open import Kics.Bag using (Dec ; yes ; no ; Discrete ; sym ; trans ; cong)
open import Kics.Runtime
open import CA13A.Stream using (Stream)
open import CA22K.Condition using (trimmed)
open import CA23R.Serve using (Going)
open import CA24N.Reach using (size)
open import CA28M.Work using (Paid ; Bought ; survey ; survey-bought ; visits ; collected)
open import CA29M.Scoped using (Event)
open import CA30N.Session using (Known-keys ; known-keys ; carried-on)
import CA31N.Shelf as Before
open Before using (Prepare ; nothing-kept ; at-once ; for-later) public

record Limits : Set where
  constructor limits
  field
    most  : Nat      -- summaries
    keys  : Nat      -- in all of them
    nodes : Nat      -- in all of them

-- `y` less `x`, if `x` is at most `y`. CA31N's `less-or-not` takes one unit after the other. A promise
-- can be a large number that no tree stands for, so here it's one comparison and one subtraction.
unless : Bool → Nat → Maybe Nat
unless true  z = nothing
unless false z = just z

less-if-fits : (x y : Nat) → Maybe Nat
less-if-fits x y = unless (y < x) (y - x)

module Shelves {L B : Set} (same? : Discrete L) (tree-of : L → Tree B) where
  open Before.Shelves same? tree-of using (Label ; label ; Keys-for ; same-label) public

  -- The nodes that a label's fuel can reach
  reachable : Label → Nat
  reachable (label l n δ) = visits n δ (tree-of l)

  record Found (x : Label) : Set where
    constructor found
    field
      its-keys : Keys-for x
      its-size : Nat
      measured : its-size ≡ reachable x

  key-list : {x : Label} → Found x → List ID
  key-list f = Known-keys.its-keys (Found.its-keys f)

  data Entry : Set where
    kept     : (x : Label) → Found x → Entry
    promised : (x : Label) → (work : Nat) → Entry

  -- What an entry is charged. For a promise it's what was promised, for both.
  keys-of nodes-of : Entry → Nat
  keys-of (kept _ f)      = size (key-list f)
  keys-of (promised _ w)  = w
  nodes-of (kept _ f)     = Found.its-size f
  nodes-of (promised _ w) = w

  -- The one that was used last comes first.
  Shelf : Set
  Shelf = List Entry

  total : (Entry → Nat) → Shelf → Nat
  total g []      = 0
  total g (e ∷ S) = g e + total g S

  how-many all-keys all-nodes : Shelf → Nat
  how-many  = total λ _ → 1
  all-keys  = total keys-of
  all-nodes = total nodes-of

  ----------------------------------------------------------------------
  -- Finding keys, with the visits that it took

  private
    Survey : Set
    Survey = Tree B × List ID

    -- The survey of a label's tree
    whole : Label → Survey
    whole (label l n δ) = trimmed n δ (tree-of l) , collected (trimmed n δ (tree-of l)) []

    taken-away : (c l w : Nat) → c + l ≡ w → w - l ≡ c
    taken-away c l w refl = go c l
      where
      +-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
      +-suc zero    b = refl
      +-suc (suc a) b = cong suc (+-suc a b)
      +0 : (a : Nat) → a + 0 ≡ a
      +0 zero    = refl
      +0 (suc a) = cong suc (+0 a)
      go : (c l : Nat) → (c + l) - l ≡ c
      go c zero    = +0 c
      go c (suc l) = trans (cong (_- suc l) (+-suc c l)) (go c l)

    its-part : {p s : Survey} {l w c : Nat} → Bought (just (p , l)) w s c → p ≡ s
    its-part {s = s} (inl (_ , e , _)) = cong contents e
      where
      contents : Paid Survey → Survey
      contents (just (x , _)) = x
      contents nothing        = s
    its-part (inr (() , _))

    its-price : {p s : Survey} {l w c : Nat} → Bought (just (p , l)) w s c → w - l ≡ c
    its-price {l = l} {w} {c} (inl (l′ , e , s)) = taken-away c l w (trans (cong (c +_) (cong left-of e)) s)
      where
      left-of : Paid Survey → Nat
      left-of (just (_ , l)) = l
      left-of nothing        = 0
    its-price (inr (() , _))

  -- The proofs are read off a survey here. The program never looks at them.
  read-off : (x : Label) (w : Nat) (r : Paid (Tree B × List ID)) → Bought r w (whole x) (reachable x) → Maybe (Found x) × Nat
  read-off (label l n δ) w (just ((p , ks) , left)) b = just (found (known-keys p ks (cong fst (its-part b)) (cong snd (its-part b))) (w - left) (its-price b)) , w - left
  read-off x             w nothing                  b = nothing , w

  look-for : (x : Label) (work : Nat) → Maybe (Found x) × Nat
  look-for (label l n δ) w = read-off (label l n δ) w (survey w n δ (tree-of l) []) (survey-bought w n δ (tree-of l) [])

  ----------------------------------------------------------------------
  -- The shelf

  -- A summary with this label, and the shelf without the label. A promise is no summary.
  take-out : (x : Label) → Shelf → Maybe (Found x) × Shelf
  this-one : {x y : Label} → Dec (y ≡ x) → Found y → Shelf → Maybe (Found x) × Shelf
  this-promise : {x y : Label} → Dec (y ≡ x) → Nat → Shelf → Maybe (Found x) × Shelf
  take-out x []                 = nothing , []
  take-out x (kept y f ∷ S)     = this-one (same-label y x) f S
  take-out x (promised y w ∷ S) = this-promise (same-label y x) w S
  this-one         (yes refl) f S = just f , S
  this-one {x} {y} (no _)     f S = shareᴸ (take-out x S) λ r → fst r , kept y f ∷ snd r
  this-promise         (yes _) w S = nothing , S
  this-promise {x} {y} (no _)  w S = shareᴸ (take-out x S) λ r → fst r , promised y w ∷ snd r

  -- From the front, whatever still fits. What is too large by itself is never kept, and it
  -- drives nothing out.
  trim    : (most keys nodes : Nat) → Shelf → Shelf
  keeping : Maybe Nat → Maybe Nat → (most keys nodes : Nat) → Entry → Shelf → Shelf
  trim zero       k n S       = []
  trim (suc most) k n []      = []
  trim (suc most) k n (e ∷ S) = keeping (less-if-fits (keys-of e) k) (less-if-fits (nodes-of e) n) most k n e S
  keeping (just k′) (just n′) most k n e S = e ∷ trim most k′ n′ S
  keeping _         _         most k n e S = trim (suc most) k n S

  put : Limits → Entry → Shelf → Shelf
  put (limits most k n) e S = trim most k n (e ∷ S)

  -- Look for all that was promised, and say what it took. A promise that wasn't enough is dropped.
  instead : {x : Label} → Maybe (Found x) × Nat → Shelf × Nat → Shelf × Nat
  instead (just f , v)  (S′ , c) = kept _ f ∷ S′ , v + c
  instead (nothing , v) (S′ , c) = S′ , v + c

  settle : Shelf → Shelf × Nat
  settle []                 = [] , 0
  settle (kept x f ∷ S)     = shareᴸ (settle S) λ r → kept x f ∷ fst r , snd r
  settle (promised x w ∷ S) = shareᴸ (look-for x w) λ b → shareᴸ (settle S) λ r → instead b r

------------------------------------------------------------------------
-- A sequence of calls, and of steps between them

module Calls {L A B C : Set} (same? : Discrete L) (tree-of : L → Tree B) (go : Going A B C) (m : Limits) where
  open Shelves same? tree-of public

  record Call : Set where
    constructor call
    field
      about        : Label
      places work  : Nat          -- for the records of this call, and its visits
      prepare      : Prepare      -- if there is no summary: CA31N's three choices, but `for-later` promises
      first-tree   : Tree A

  data Step : Set where
    a-call    : Call → Step
    settling  : Step

  record Reply : Set where
    constructor reply
    field
      from-shelf : Bool
      prepared   : Nat               -- visits for keys before the first pair, besides the call's own
      stream     : Stream (Event C)

  serve-with : (c : Call) → Maybe (Found (Call.about c)) → Stream (Event C)
  serve-with (call (label l n δ) places work _ t) f = carried-on places work n δ (tree-of l) go (only-keys f) t
    where
    only-keys : Maybe (Found (label l n δ)) → Maybe (Known-keys n δ (tree-of l))
    only-keys (just f) = just (Found.its-keys f)
    only-keys nothing  = nothing

  -- `S` is the shelf, and `S′` the one without this call's label.
  bought : (c : Call) → Maybe (Found (Call.about c)) × Nat → (S S′ : Shelf) → Reply × Shelf
  bought c (just f , v)  S S′ = reply false v (serve-with c (just f)) , put m (kept (Call.about c) f) S′
  bought c (nothing , v) S S′ = reply false v (serve-with c nothing) , S

  missed : (c : Call) → Prepare → (S S′ : Shelf) → Reply × Shelf
  missed c nothing-kept  S S′ = reply false 0 (serve-with c nothing) , S
  missed c (at-once w)   S S′ = bought c (look-for (Call.about c) w) S S′
  missed c (for-later w) S S′ = reply false 0 (serve-with c nothing) , put m (promised (Call.about c) w) S′

  served : (c : Call) → Maybe (Found (Call.about c)) × Shelf → Shelf → Reply × Shelf
  served c (just f  , S′) S = reply true 0 (serve-with c (just f)) , kept (Call.about c) f ∷ S′
  served c (nothing , S′) S = missed c (Call.prepare c) S S′

  one-call : Call → Shelf → Reply × Shelf
  one-call c S = served c (take-out (Call.about c) S) S

  -- What a step says, with the shelf after it: a reply, or the visits of a settling
  one-step : Step → Shelf → (Reply ⊎ Nat) × Shelf
  one-step (a-call c) S = shareᴸ (one-call c S) λ r → inl (fst r) , snd r
  one-step settling   S = shareᴸ (settle S) λ r → inr (snd r) , fst r

  session : List Step → Shelf → List ((Reply ⊎ Nat) × Shelf)
  session []       S = []
  session (p ∷ ps) S = shareᴸ (one-step p S) λ r → r ∷ session ps (snd r)
