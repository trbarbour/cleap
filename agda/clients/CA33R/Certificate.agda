{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33R, what computes: CA33D's test, done bit by bit while the solves come in, and CA33F's client
-- with it. Given is one of three classes for each member. What the test needs is a list: that the
-- pairs of each class are empty, and then the numbers of the pairs and triples of different classes. The
-- list is gone through once. At a question that the ledger has no exact answer to it stops, and goes
-- on from there after the next solve. So the ledger isn't read again for what was passed.
--
-- It ends in one of two ways. If the list is through, the number is all singles and triples less all
-- pairs. If a pair of one class isn't empty, the classes are wrong: the certificate is refused for good,
-- and never gives a number. Then the client goes on as CA33F's does.

module CA33R.Certificate where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA13D.Arithmetic using (choose)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger
open import CA30R.Spend using (Question ; pair)
open import CA31E.Resume using (unasked)
open import CA31P.Hints using (Hints)
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA32E.Apart using (Way)
open import CA32E.Ready using (module Zeros ; with-zeros)
open import CA32P.Escape using (known)
open import CA33D.Classes using (Class ; one-class ; Named ; needed-pairs ; needed-triples ; all-singles ; with-classes)
open import CA33F.Tail using (ledger ; Asked ; plain ; worth ; every ; module Answer ; bounds-of ; in-round ; one-then-tail) renaming (known to with-ledger)
open import CA33R.Stop using (module Certified)

private variable
  A B : Set
  j m n : Nat

------------------------------------------------------------------------
-- 1. What is needed

data Part : Set where
  empty less more : Part     -- must be 0, is taken off, is added

Need : Nat → Set
Need n = Part × Question n

-- The pairs of one class
partners-in : Family (Named n) m → Named n → List (Question n)
partners-in {m = zero}  _              _       = []
partners-in {m = suc m} (ms , (a , c)) (b , e) = choose (one-class c e) (pair a b ∷ partners-in ms (b , e)) (partners-in ms (b , e))

class-pairs : Family (Named n) m → List (Question n)
class-pairs {m = zero}  _        = []
class-pairs {m = suc m} (ms , i) = partners-in ms i ++ class-pairs ms

needs : Family Class n → List (Need n)
needs cs = from (with-classes cs)
  where
  from : Family (Named _) _ → List (Need _)
  from ms = every (empty ,_) (class-pairs ms) ++ (every (less ,_) (needed-pairs ms) ++ every (more ,_) (needed-triples ms))

------------------------------------------------------------------------
-- 2. The certificate

data Certificate (n : Nat) : Set where
  going   : (off on : Nat) → Need n → List (Need n) → Certificate n   -- waits for the first of these
  counted : Nat → Certificate n
  refused : Question n → Certificate n                                -- not empty, but of one class

module _ (ns : Family Nat n) (t : Ledger n) where

  mutual

    -- `off` is taken off in the end, and `on` is added up.
    pass : (off on : Nat) → List (Need n) → Certificate n
    pass off on []             = counted (on - off)
    pass off on ((p , q) ∷ ws) = pass-if off on p q ws (unasked ns t q)

    pass-if : (off on : Nat) → Part → Question n → List (Need n) → Bool → Certificate n
    pass-if off on p q ws true  = going off on (p , q) ws
    pass-if off on p q ws false = take off on p q ws (known ns t q)

    take : (off on : Nat) → Part → Question n → List (Need n) → Nat → Certificate n
    take off on p     q ws zero      = pass off on ws
    take off on empty q ws (suc _)   = refused q
    take off on less  q ws v@(suc _) = pass (off + v) on ws
    take off on more  q ws v@(suc _) = pass off (on + v) ws

  up-to-date : Certificate n → Certificate n
  up-to-date (going off on w ws) = pass off on (w ∷ ws)
  up-to-date (counted u)         = counted u
  up-to-date (refused q)         = refused q

  certificate : Family Class n → Certificate n
  certificate cs = pass 0 (all-singles ns) (needs cs)

number-of : Certificate n → Maybe Nat
number-of (going _ _ _ _) = nothing
number-of (counted u)     = just u
number-of (refused _)     = nothing

asks-for : Certificate n → List (Asked n)
asks-for (going _ _ w ws) = every (λ w → plain (snd w)) (w ∷ ws)
asks-for (counted _)      = []
asks-for (refused _)      = []

------------------------------------------------------------------------
-- 3. CA33F's client with it

module Stopping (which : Choice n) (group : Nat) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (steps : List Step) (period : Maybe Nat) (cs : Family Class n) where

  open Certified {R = Step} (worth ns) (bounds-of which group ns) (in-round which group ns) (one-then-tail which group ns) period
                 (Answer.learn meet number xs ns) (λ t → up-to-date ns (ledger t)) number-of asks-for public

  start : Hints n → Client
  start zs = from (with-zeros zs (fresh ns))
    where
    from : Ledger n → Client
    from t = opened steps (with-ledger t 0 0 , certificate ns t cs)

  -- What it knows now
  ledger-now : Client → Ledger n
  ledger-now c = ledger (fst (ledger-of c))

  certificate-now : Client → Certificate n
  certificate-now c = snd (ledger-of c)

-- For blocks: the pairs `tried` are tested, and no solve is paid for that.
module _ (which : Choice n) (group : Nat) (way : Way j) (tried : Hints n) (steps : List Step) (period : Maybe Nat) (cs : Family Class n) where

  after-parts : List Nat → Family (Block j) n → Limits
  after-parts parts as = from (each tuples as) (Zeros.proved way as tried)
    where
    from : Family Nat n → Hints n → Limits
    from ns zs = C.best (fst (C.add-all parts (C.start zs , 0)))
      where
      module C = Stopping which group joint tuples as ns steps period cs
