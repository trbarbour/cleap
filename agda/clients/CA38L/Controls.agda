{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38L, closed cases with numbers written by hand: the smallest families of the comparison that show each effect. Members are written as their places, the oldest one as 0.
module CA38L.Controls where

open import Kics.Base
open import CA15C.Finite using (size)
open import CA13H.Language using (Var ; Atom ; _is_ ; _≐_ ; _≢_)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Limits ; from-to)
open import CA30R.Spend using (Question ; pair ; triple)
open import CA31R.Tight using (Step ; upper-first)
open import CA32D.Many using (if-gaining)
open import CA32E.Apart using (by-position)
open import CA32E.Ready using (module Zeros ; all-pairs)
open import CA33F.Tail using (Known ; Asked ; question)
open import CA36D.Controls using () renaming (places to named)
open import CA36H.Carried using (Carried ; How ; glance ; sweep ; untouched ; number-of ; owing ; looked)
open import CA37D.Client using (tail-of)
open import CA37D.Controls using (two-and-two)
open import CA37D.Turns using (Region ; Policy ; in-rotation ; smallest-first)
open import CA37H.Paced using (Pace ; waiting ; each-of)
open import CA37S.Controls using (plainly ; five)
open import CA37S.Queues
open import CA38L.Client

private variable
  j n : Nat

-- What is published, what this look read, the client's own limits, a reading with no test of the whole ledger, how many pairs or triples the test still waits for, its number, and for each queue the
-- members, limits and next question
record Shown : Set where
  constructor shown
  field
    so-far now : Limits
    own by-sum : Limits
    owed       : Nat
    number     : Maybe Nat
    each-one   : List (List Nat × (Limits × List Nat))

its-places : Question n → List Nat
its-places (pair a b)     = named (a ∷ b ∷ [])
its-places (triple a b c) = named (a ∷ b ∷ c ∷ [])

module With (as : Family (Block j) n) (policy : Policy) (steps : List Step) (last : Known n → List (Asked n)) (period : Maybe Nat) (pace : Pace) where
  open Carrying plainly if-gaining policy last joint tuples as (each tuples as) steps period hiding (Next ; next)

  client-after : List (Nat × How) → Carrying
  client-after gs = grants gs (begin-carrying glance pace (Zeros.proved by-position as (all-pairs n)) 30)

  after : List (Nat × How) → Shown
  after gs = view (client-after gs)
    where
    told : List (Queue _) → List (List Nat × (Limits × List Nat))
    told []                            = []
    told (queue g k nothing-open ∷ ws) = (named g , k , []) ∷ told ws
    told (queue g k (next q _) ∷ ws)   = (named g , k , its-places (question q)) ∷ told ws
    view : Carrying → Shown
    view (carrying (publishing (running _ w@(queued s ws) _) k) c) = shown k (reading-of w c) (best (client s)) (sum-limits w) (owing c) (number-of c) (told ws)

private
  x y z : Var 3
  x = inl tt
  y = inr (inl tt)
  z = inr (inr (inl tt))

  on : List (Atom 3) → Block 3
  on cs = block 3 (((tt , z) , y) , x) cs

-- y is 1, x and y differ, x and z agree, x and y agree
four-of-them : Family (Block 3) 4
four-of-them = (((tt , on (y is true ∷ [])) , on (y ≢ x ∷ [])) , on (z ≐ x ∷ [])) , on (y ≐ x ∷ [])

-- Three blocks with no position, so each one has one tuple, and it is the same
three-alike : Family (Block 0) 3
three-alike = ((tt , block 0 tt []) , block 0 tt []) , block 0 tt []

------------------------------------------------------------------------
-- 1. An empty bridge, and another next question. CA37D's four blocks: the fifth solve says that the last two regions share nothing.

module Four = With two-and-two in-rotation [] (λ _ → []) (just 0) waiting

-- One queue, and then two. The test isn't told: the pair that it waited for has its answer now, and one more is open.
bridge : (Four.after ((4 , glance) ∷ []) ≡ shown (from-to 20 28) (from-to 20 28) (from-to 20 28) (from-to 20 28) 2 nothing ((3 ∷ 2 ∷ 1 ∷ 0 ∷ [] , from-to 20 28 , 0 ∷ 2 ∷ []) ∷ []))
       × (Four.after ((4 , glance) ∷ (1 , glance) ∷ []) ≡ shown (from-to 20 28) (from-to 20 28) (from-to 20 28) (from-to 20 28) 1 nothing ((3 ∷ 2 ∷ [] , from-to 12 12 , []) ∷ (1 ∷ 0 ∷ [] , from-to 8 16 , 0 ∷ 1 ∷ []) ∷ []))
bridge = refl , refl

-- What was carried over the bridge is as good as a first look behind it, of either kind.
over-the-bridge : (Four.after ((4 , glance) ∷ (1 , glance) ∷ []) ≡ Four.after ((5 , glance) ∷ [])) × (Four.after ((4 , sweep) ∷ (1 , sweep) ∷ []) ≡ Four.after ((5 , sweep) ∷ []))
over-the-bridge = refl , refl

-- The third solve changes no limits, but what is asked next.
another-question : (Four.after ((2 , glance) ∷ []) ≡ shown (from-to 12 28) (from-to 12 28) (from-to 12 28) (from-to 12 28) 4 nothing ((3 ∷ 2 ∷ 1 ∷ 0 ∷ [] , from-to 12 28 , 0 ∷ 3 ∷ []) ∷ []))
                 × (Four.after ((2 , glance) ∷ (1 , glance) ∷ []) ≡ shown (from-to 12 28) (from-to 12 28) (from-to 12 28) (from-to 12 28) 3 nothing ((3 ∷ 2 ∷ 1 ∷ 0 ∷ [] , from-to 12 28 , 1 ∷ 2 ∷ []) ∷ []))
another-question = refl , refl

------------------------------------------------------------------------
-- 2. The test has the number, and the client's own limits don't. After the seventh solve one triple is missing. After the eighth one the client still says 7 to 8.
-- But the only queue, which CA37S doesn't read, says 8 as well.

module Told = With four-of-them in-rotation [] (λ _ → []) nothing waiting

one-missing : Told.after ((7 , glance) ∷ []) ≡ shown (from-to 7 9) (from-to 7 9) (from-to 7 9) (from-to 7 9) 1 nothing ((3 ∷ 2 ∷ 1 ∷ 0 ∷ [] , from-to 7 9 , 0 ∷ 1 ∷ 2 ∷ []) ∷ [])
one-missing = refl

by-the-test : Told.after ((7 , glance) ∷ (1 , glance) ∷ []) ≡ shown (from-to 8 8) (from-to 8 8) (from-to 7 8) (from-to 8 8) 0 (just 8) ((3 ∷ 2 ∷ 1 ∷ 0 ∷ [] , from-to 8 8 , []) ∷ [])
by-the-test = refl

------------------------------------------------------------------------
-- 3. The only queue can know more than the test. Here the client looks at its own limits only between its rounds. After the first solve it says 1 to 3, and the test has no number.
-- The queue was read from the ledger and says 1 to 2.

module Alike = With three-alike in-rotation upper-first (tail-of if-gaining (each tuples three-alike)) nothing waiting

one-queue : Alike.after ((1 , glance) ∷ []) ≡ shown (from-to 1 3) (from-to 1 3) (from-to 1 3) (from-to 1 2) 2 nothing ((2 ∷ 1 ∷ 0 ∷ [] , from-to 1 2 , 0 ∷ 2 ∷ []) ∷ [])
one-queue = refl

------------------------------------------------------------------------
-- 4. What is published is still the cut of all looks (CA37S's five blocks). Two looks together give 8, and the second one reads 7 to 8.

module Late = With five in-rotation upper-first (tail-of if-gaining (each tuples five)) nothing waiting

both-looks : (Shown.so-far (Late.after ((2 , glance) ∷ (1 , glance) ∷ [])) ≡ from-to 8 8) × ((Shown.now (Late.after ((2 , glance) ∷ (1 , glance) ∷ [])) ≡ from-to 7 8) × (Shown.so-far (Late.after ((3 , glance) ∷ [])) ≡ from-to 7 8))
both-looks = refl , refl , refl

-- After the first solve a glance stops at the first pair that is open and leaves the rest as it was. A sweep finds that only three are open. Both read the same.
two-ways : (Shown.owed (Late.after ((1 , glance) ∷ [])) ≡ 5) × ((Shown.owed (Late.after ((1 , sweep) ∷ [])) ≡ 3) × (Shown.now (Late.after ((1 , glance) ∷ [])) ≡ Shown.now (Late.after ((1 , sweep) ∷ []))))
two-ways = refl , refl , refl
