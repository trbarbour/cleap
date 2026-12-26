{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20D, closed cases with results written by hand, and wrong ways to resume refuted.
module CA20D.Controls where

open import Kics.Base
open import Kics.Bag using (cong ; each)
open import Kics.Runtime
open import CA14C.Program
open import CA18D.Word using (length)
open import CA19B.Plan
open import CA19B.Words using (stopped ; cut-if-any)
open import CA20D.Account
open import CA20D.Placed using (walk)

a b c : ID
a = false ∷ []
b = true ∷ []
c = false ∷ false ∷ []

leaf : Nat → Plan Nat
leaf n = block 0 tt [] λ _ → n

dead : Plan Nat
dead = block 0 tt (bit true ≐ bit false ∷ []) λ _ → 9

from-start : Nat → Plan Nat → Account Nat
from-start f = account f [] []

------------------------------------------------------------------------
-- 1. Two leaves that draw nothing, under one open split. One prefix stopped, two branches did.

pair : Plan Nat
pair = split a (leaf 1) (leaf 2)

pair-stops : from-start 0 pair ≡ wait (held [] [] (unsplit a (leaf 1) (leaf 2))) ∷ []
pair-stops = refl

pair-counts : (length (stopped 0 [] pair) ≡ 2) × (length (waiting (from-start 0 pair)) ≡ 1)
pair-counts = refl , refl

pair-goes-on : resume-all 1 (from-start 0 pair) ≡ have (1 ∷ []) ∷ have (2 ∷ []) ∷ []
pair-goes-on = refl

FlatCounts : Set
FlatCounts = (p : Plan Nat) (f : Nat) → length (stopped f [] p) ≡ length (waiting (from-start f p))
not-flat-counts : FlatCounts → ⊥
not-flat-counts e with e pair 0
... | ()

------------------------------------------------------------------------
-- 2. An unaffordable subtree without an answer, before a success on the right

hopeless : Plan Nat
hopeless = split a (split b dead dead) (leaf 7)

hopeless-stops : from-start 1 hopeless ≡ wait (held ((a , false) ∷ []) ((a , false) ∷ []) (unsplit b dead dead)) ∷ have (7 ∷ []) ∷ []
hopeless-stops = refl

hopeless-seen : (told-by (from-start 1 hopeless) ≡ outcome (7 ∷ []) cut) × (told-by (resume-all 1 (from-start 1 hopeless)) ≡ outcome (7 ∷ []) exhausted)
hopeless-seen = refl , refl

-- The stored position leads to the item. The same bits under another key lead nowhere.
hopeless-place : (walk [] hopeless ((a , false) ∷ []) ≡ just (1 , ((a , false) ∷ []) , split b dead dead))
               × (walk [] hopeless ((c , false) ∷ []) ≡ nothing)
hopeless-place = refl , refl

-- More fuel brings no answer, and still the item can't be dropped: it is why the search is cut.
fruitful : Nat → Held Nat → Bool
fruitful g h = has-one (answers (told-by (resume g h)))
  where
  has-one : List Nat → Bool
  has-one []      = false
  has-one (_ ∷ _) = true

OnlyFruitful : Set
OnlyFruitful = (p : Plan Nat) (f : Nat) → status (search f [] (tree p)) ≡ cut-if-any (select (fruitful 9) (waiting (from-start f p)))
not-only-fruitful : OnlyFruitful → ⊥
not-only-fruitful e with e hopeless 1
... | ()

------------------------------------------------------------------------
-- 3. One key twice

-- The block has two bits and one key, so it owes one unit.
twins : Plan Nat
twins = block 2 (a , a , tt) [] λ ρ → bit-value (fst ρ) + bit-value (fst (snd ρ))
  where
  bit-value : Bool → Nat
  bit-value false = 0
  bit-value true  = 1

twins-owe : (waiting (from-start 0 twins) ≡ held [] [] (part 2 (a , a , tt) [] _ 0) ∷ []) × (resume-all 1 (from-start 0 twins) ≡ have (0 ∷ 2 ∷ []) ∷ [])
twins-owe = refl , refl

-- The key of the block was decided on the way: it costs nothing there.
again : Plan Nat
again = split a (split b (block 1 (a , tt) [] λ { (false , _) → 3 ; (true , _) → 4 }) (leaf 5)) (leaf 6)

again-goes-on : (told-by (from-start 1 again) ≡ outcome (6 ∷ []) cut) × (resume-all 1 (from-start 1 again) ≡ have (3 ∷ []) ∷ have (5 ∷ []) ∷ have (6 ∷ []) ∷ [])
again-goes-on = refl , refl

-- Without the kept decisions the block would ask for its key again, and both its bits would do.
forgetful : Nat → Item Nat → Account Nat
forgetful g (have xs) = have xs ∷ []
forgetful g (wait h)  = resume g (held [] (position h) (work h))

Forgetful : Set
Forgetful = (p : Plan Nat) (f g : Nat) → told-by (each (from-start f p) (forgetful g)) ≡ search (f + g) [] (tree p)
not-forgetful : Forgetful → ⊥
not-forgetful e with cong status (e again 1 1)
... | ()

------------------------------------------------------------------------
-- 4. A stop inside a block. Three keys, two units paid, one item that owes one unit.

number : Bits 3 → Nat
number (x , y , z , _) = twice (twice (one-bit x) + one-bit y) + one-bit z
  where
  one-bit : Bool → Nat
  one-bit false = 0
  one-bit true  = 1
  twice : Nat → Nat
  twice n = n + n

inside : Plan Nat
inside = block 3 (a , b , c , tt) [] number

inside-stops : from-start 2 inside ≡ wait (held [] [] (part 3 (a , b , c , tt) [] number 0)) ∷ []
inside-stops = refl

inside-goes-on : resume-all 1 (from-start 2 inside) ≡ have (0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ 6 ∷ 7 ∷ []) ∷ []
inside-goes-on = refl

-- Starting the block again loses the two units. That is a replay, and its price is to be added.
replayed : Nat → Item Nat → Account Nat
replayed g (have xs) = have xs ∷ []
replayed g (wait h)  = account g (decisions h) (position h) (plan-of (work h))

replay-costs : (told-by (each (from-start 2 inside) (replayed 1)) ≡ outcome [] cut) × (each (from-start 2 inside) (replayed 3) ≡ from-start 3 inside)
replay-costs = refl , refl

FreeReplay : Set
FreeReplay = (p : Plan Nat) (f g : Nat) → each (from-start f p) (replayed g) ≡ from-start (f + g) p
not-free-replay : FreeReplay → ⊥
not-free-replay e with cong (λ is → status (told-by is)) (e inside 2 1)
... | ()

------------------------------------------------------------------------
-- 5. New successes at the end. Everything is found, in the wrong order.

late-left : Plan Nat
late-left = split a (split b (leaf 1) (leaf 2)) (leaf 3)

behind-all : Nat → Account Nat → Account Nat
behind-all g is = each is finished ++ each (waiting is) (resume g)
  where
  finished : Item Nat → Account Nat
  finished (have xs) = have xs ∷ []
  finished (wait _)  = []

two-orders : (told-by (resume-all 1 (from-start 1 late-left)) ≡ outcome (1 ∷ 2 ∷ 3 ∷ []) exhausted)
           × (told-by (behind-all 1 (from-start 1 late-left)) ≡ outcome (3 ∷ 1 ∷ 2 ∷ []) exhausted)
two-orders = refl , refl

AtTheEnd : Set
AtTheEnd = (p : Plan Nat) (f g : Nat) → told-by (behind-all g (from-start f p)) ≡ search (f + g) [] (tree p)
not-at-the-end : AtTheEnd → ⊥
not-at-the-end e with cong (λ o → first-of (answers o)) (e late-left 1 1)
  where
  first-of : List Nat → Nat
  first-of []      = 0
  first-of (n ∷ _) = n
... | ()

------------------------------------------------------------------------
-- 6. Two stops with a success between them: both come back to their own places.

around : Plan Nat
around = split a (split b (split c (leaf 1) (leaf 2)) (leaf 3)) (split b (leaf 4) (split c (leaf 5) (leaf 6)))

around-seen : (told-by (from-start 2 around) ≡ outcome (3 ∷ 4 ∷ []) cut)
            × (map position (waiting (from-start 2 around)) ≡ ((a , false) ∷ (b , false) ∷ []) ∷ ((a , true) ∷ (b , true) ∷ []) ∷ [])
            × (told-by (resume-all 1 (from-start 2 around)) ≡ outcome (1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ 6 ∷ []) exhausted)
around-seen = refl , refl , refl
