{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37H, what computes: CA36S's client with both things carried, and a say in when the work on the parts is done.
--   In CA36S that work waits until somebody looks. Until then each solve leaves an open sum behind, which holds the states before and after it.
-- Here the parts are brought up to date after some of the solves, whether anybody looks or not. A `Pace` says after which ones, and an `Amount` how far:
--
--   * `shape`: who is in which part. The limits of a part still wait, and with them the ledger of its last answer. So at most one ledger waits
--     for each part, and no limit is worked out that nobody reads.
--   * `full`: the limits of each part too.
--
-- `force x f` stands for `f x` where x is worked out first. No module of the core may do that. So it is a parameter here, and the theorems hold
-- for any one that has this law (`Right`). The program puts `primForce` in its place.
module CA37H.Paced where

open import Kics.Base
open import CA29D.Forest using (Family)
open import CA31P.Hints using (Hints)
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA36H.Carried using (Carried ; pairing ; adding ; counted ; never ; How)
open import CA36S.Joined using (module Joining)
open import CA36S.Kept using (Part ; held ; Tally)
open import CA30R.Ledger using (from-to)

private variable
  A : Set
  n : Nat

------------------------------------------------------------------------
-- 1. After which solves

data Pace : Set where
  waiting : Pace                                                    -- never, as in CA36S
  passing   : (left interval : Nat) (doubling : Bool) → Pace          -- so many are passed over first, and from then on `interval` between two

-- After each, after each second one, and so on
each-of : (suc-interval : Nat) → Pace
each-of zero    = waiting
each-of (suc i) = passing i i false

-- After the solves 1, 3, 7, 15 and so on
doubled : Pace
doubled = passing 0 0 true

longer : Bool → Nat → Nat
longer true  i = suc (i + i)
longer false i = i

data Amount : Set where
  shape full : Amount

------------------------------------------------------------------------
-- 2. Work done in its place

-- What such work leaves behind. It must be a type with two values. Agda's compiler erases each function into a type that has only one,
-- also into a data type with a single constructor, and then none of the work is done. No proof sees that. `ca37h/run.py` counts it.
Done : Set
Done = Bool

done : Done
done = true

spine : List A → Done
spine []       = done
spine (_ ∷ xs) = spine xs

Force : Set₁
Force = {A B : Set} → A → (A → B) → B

module Settling (force : Force) where

  tallied : Tally → Done
  tallied (r , from-to l h) = force r λ _ → force l λ _ → force h λ _ → done

  counts : Amount → Tally → Done → Done
  counts shape k d = d
  counts full  k d = force (tallied k) λ _ → d

  parts-done : Amount → List (Part n) → Done
  parts-done a []               = done
  parts-done a (held ms k ∷ ps) = force (spine ms) λ _ → counts a k (parts-done a ps)

  -- What CA36H carries: the sums, and the first open question if there is one
  carried-done : Carried n → Done
  carried-done (pairing _ off on qs) = force off λ _ → force on λ _ → force qs λ _ → done
  carried-done (adding off on qs fs) = force off λ _ → force on λ _ → force qs λ _ → force fs λ _ → done
  carried-done (counted u)           = force u λ _ → done
  carried-done (never _)             = done

------------------------------------------------------------------------
-- 3. The client

module Pacing (force : Force) (which : {m : Nat} → Choice m) (group : Nat) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (steps : List Step) (period : Maybe Nat) (amount : Amount) where
  open Joining which group meet number xs ns steps period public
  open Settling force

  settled : {B : Set} → Watched → (Watched → B) → B
  settled w k = force (parts-done amount (its-parts w)) λ _ → k w

  -- One solve is over.
  turn : {B : Set} → Pace → Watched → (Pace → Watched → B) → B
  turn waiting             w k = k waiting w
  turn (passing (suc m) i d) w k = k (passing m i d) w
  turn (passing zero    i d) w k = settled w (k (passing (longer d i) (longer d i) d))

  data Paced : Set where
    paced : Pace → Watched → (left : Nat) → Paced

  without-pace : Paced → Watched × Nat
  without-pace (paced _ w left) = w , left

  its-pace : Paced → Pace
  its-pace (paced p _ _) = p

  -- CA36S's `watch`, with a turn after each solve
  mutual

    run : Nat → Pace → Watched → Paced
    run zero    p w              = paced p w zero
    run (suc a) p (watched s ps) = behind a p s ps (spend 1 s)

    behind : Nat → Pace → State → List (Part n) → State × Nat → Paced
    behind a p old ps (new , zero)  = turn p (watched new (newest old new (paid new) ps)) (run a)
    behind a p old ps (new , suc _) = paced p (watched new ps) (suc a)

  data Going : Set where
    going : Pace → Joined → Going

  its-joined : Going → Joined
  its-joined (going _ j) = j

  begin-going : Pace → Hints n → (budget : Nat) → Going
  begin-going p zs b = going p (begin-joined zs b)

  -- The caller looks here, so what is carried is needed.
  kept : Pace → Joined → Going
  kept waiting         j                 = going waiting j
  kept p@(passing _ _ _) j@(joined w left c) = force (carried-done c) λ _ → going p j

  looking : How → Carried n → Paced → Going
  looking how c (paced p w left) = kept p (look-on how c (w , left))

  -- One more part of the credit, and then a look
  proceed : Nat × How → Going → Going
  proceed (a , how) (going p (joined w left c)) = looking how c (run (left + a) p w)

  proceeds : List (Nat × How) → Going → Going
  proceeds []       g = g
  proceeds (q ∷ qs) g = proceeds qs (proceed q g)

  -- What the caller sees at each look
  views : {V : Set} → (Joined → V) → List (Nat × How) → Going → List V
  views see []       g = []
  views see (q ∷ qs) g = shown (proceed q g)
    where
    shown : Going → List _
    shown g = see (its-joined g) ∷ views see qs g

-- The same in CA36S
module _ (which : {m : Nat} → Choice m) (group : Nat) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (steps : List Step) (period : Maybe Nat) where
  open Joining which group meet number xs ns steps period

  lazy-views : {V : Set} → (Joined → V) → List (Nat × How) → Joined → List V
  lazy-views see []       j = []
  lazy-views see (q ∷ qs) j = shown (grant q j)
    where
    shown : Joined → List _
    shown j = see j ∷ lazy-views see qs j
