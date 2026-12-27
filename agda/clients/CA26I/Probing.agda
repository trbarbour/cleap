{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26I, the part that runs: where does a session give its k-th answer? Each probe asks
-- the same session for k answers within some number of transitions. The caller is told how
-- many answers came, and nothing else: no answer, no status and no cost. That is the type of
-- `look`, so a caller that reads a cost isn't well typed.
--
-- `locate` halves. It may, since the number of answers only grows with the quota. Equality
-- of pages doesn't have this property, and nothing here compares pages.
--
-- `keep-on` finds the same place by going on with the session, one transition at a time.
-- No proof is here; CA26I.Halving and CA26I.Right have what holds.
module CA26I.Probing where

open import Kics.Base
open import Kics.Runtime using (Status; exhausted; cut)
open import Agda.Builtin.Nat using (_-_; div-helper)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (_answers-within_)
open import CA11J.RoundsStores using (Keeping; SessionIn; more-in; state-in)
open import CA11J.RoundsCounted using (ReplyIn; reply-in; more-counted-in)
open import CA13D.Arithmetic using (_≤ᵇ_)

private variable
  A R : Set

------------------------------------------------------------------------
-- Callers

data Caller (R : Set) : Set where
  done : R → Caller R
  look : (quota : Nat) → (answers : Nat → Caller R) → Caller R

-- What it returns, and the quotas that it asks with, if the replies are those of f.
told : (Nat → Nat) → Caller R → R
told f (done r)   = r
told f (look w c) = told f (c (f w))

asked : (Nat → Nat) → Caller R → List Nat
asked f (done r)   = []
asked f (look w c) = w ∷ asked f (c (f w))

------------------------------------------------------------------------
-- By halving

-- Rounded down. The machine divides.
half : Nat → Nat
half w = div-helper 0 1 w 1

-- Within lo transitions there are fewer than k answers, and within lo + w there are k. The
-- first number bounds the depth, and any that isn't below w - 1 will do.
halve     : (depth k lo w : Nat) → Caller (Maybe Nat)
halve-at  : (depth k lo w half : Nat) → Caller (Maybe Nat)
halve-for : (depth k lo w half : Nat) → Bool → Caller (Maybe Nat)
halve zero    k lo w = done (just (lo + w))
halve (suc d) k lo w = halve-at d k lo w (half w)
halve-at d k lo w zero      = done (just (lo + w))
halve-at d k lo w m@(suc _) = look (lo + m) λ n → halve-for d k lo w m (k ≤ᵇ n)
halve-for d k lo w m true  = halve d k lo m
halve-for d k lo w m false = halve d k (lo + m) (half (suc w))

-- The least number of transitions that gives k answers, or `nothing` if L don't. The first
-- probe is the only one that may go through all of L.
locate    : (k L : Nat) → Caller (Maybe Nat)
locate-if : (k L : Nat) → Bool → Caller (Maybe Nat)
locate zero      L = done (just 0)
locate k@(suc _) L = look L λ n → locate-if k L (k ≤ᵇ n)
locate-if k L true  = halve L k 0 L
locate-if k L false = done nothing

------------------------------------------------------------------------
-- A caller's probes of a session. The work is counted beside it, and it isn't told.

record Tally (R : Set) : Set where
  constructor tally
  field
    result : R
    probes : Nat
    made   : Nat          -- transitions, by CA11J's count

probing : (h : Keeping) (k : Nat) → SessionIn h A → Caller R → (probes made : Nat) → Tally R
probing h k x (done r)   p m = tally r p m
probing h k x (look w c) p m = on (more-counted-in h (k answers-within w) x)
  where
  on : ReplyIn h _ → Tally _
  on (reply-in vs _ n) = probing h k x (c (length vs)) (suc p) (m + n)

------------------------------------------------------------------------
-- By going on

-- What is left of the quota when the k-th answer has come.
walk    : (h : Keeping) (left k : Nat) → SessionIn h A → Maybe Nat
walk-if : (h : Keeping) → Status → (left k : Nat) → SessionIn h A → Maybe Nat
walk-on : (h : Keeping) (left k : Nat) → List A × SessionIn h A → Maybe Nat
walk h l       zero    x = just l
walk h zero    (suc k) x = nothing
walk h (suc l) (suc k) x = walk-if h (state-in h x) l k x
walk-if h exhausted l k x = nothing
walk-if h cut       l k x = walk-on h l k (more-in h (1 answers-within 1) x)
walk-on h l k ([]    , y) = walk h l (suc k) y
walk-on h l k (_ ∷ _ , y) = walk h l k y

keep-on : (h : Keeping) (k L : Nat) → SessionIn h A → Maybe Nat
keep-on h k L x = by (walk h L k x)
  where
  by : Maybe Nat → Maybe Nat
  by (just l) = just (L - l)
  by nothing  = nothing
