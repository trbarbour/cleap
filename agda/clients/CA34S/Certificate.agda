{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34S, what computes: CA34H's test, done bit by bit while the solves come in, as the certificate of CA33R's
-- client. The caller gives no classes. If of any four members two are apart, the union is all singles and triples less all
-- pairs. The certificate gets there in two walks, and between two solves it stays where it is.
--
--   1. All pairs, member by member. When a member's pairs are known, it looks for three earlier ones that are neighbours of
--      it and of each other. If there are any, it is refused for good and never gives a number.
--   2. The triples of three neighbours. They are listed when all pairs are known, and not before: a pair that turns out to be
--      empty takes away each triple with it.
--
-- So it never asks for a triple that lies in an empty pair, although nobody knew at the start that it was empty.

module CA34S.Certificate where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA13H.Language using (Var)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each ; everyone)
open import CA30R.Ledger
open import CA30R.Spend using (Question ; pair)
open import CA31E.Resume using (unasked)
open import CA31P.Hints using (Hints)
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA32E.Apart using (Way)
open import CA32E.Ready using (module Zeros ; with-zeros)
open import CA32P.Escape using (known)
open import CA33D.Classes using (all-singles)
open import CA33F.Tail using (ledger ; Asked ; plain ; worth ; every ; module Answer ; bounds-of ; in-round ; one-then-tail) renaming (known to with-ledger)
open import CA33R.Stop using (module Certified)
open import CA34H.Cliques using (Groups ; ends ; below ; names ; near ; groups ; Four ; four ; fours-in ; triples-in ; all-groups)

private variable
  j n : Nat

------------------------------------------------------------------------
-- 1. The first walk

data Stop (n : Nat) : Set where
  compare : (earlier later : Var n) → Stop n         -- the number of this pair
  survey  : Var n → List (Var n) → Stop n            -- are three of these, all earlier, neighbours of it and of each other?

against : Var n → List (Var n) → List (Stop n) → List (Stop n)
against i []       ws = ws
against i (m ∷ ms) ws = compare m i ∷ against i ms ws

-- The oldest member comes first. `ws` follows.
walk : List (Var n) → List (Stop n) → List (Stop n)
walk []       ws = ws
walk (i ∷ ms) ws = walk ms (against i ms (survey i ms ∷ ws))

whole-walk : (n : Nat) → List (Stop n)
whole-walk n = walk (names (everyone n)) []

------------------------------------------------------------------------
-- 2. The certificate

data Certificate (n : Nat) : Set where
  pairing : (off : Nat) → (earlier later : Var n) → List (Stop n) → Certificate n      -- waits for this pair
  adding  : (off on : Nat) → Question n → List (Question n) → Certificate n             -- waits for this triple
  counted : Nat → Certificate n
  refused : Four n → Certificate n                                                       -- any two of them share something

module _ (ns : Family Nat n) (t : Ledger n) where

  fours-with : Var n → List (Var n) → List (Four n)
  fours-with i ms = below (λ j → below λ k → ends λ m → four m k j i) (groups t 3 (near t i ms))

  mutual

    -- `off` is taken off in the end, and `on` is added up.
    add : (off on : Nat) → List (Question n) → Certificate n
    add off on []       = counted (on - off)
    add off on (q ∷ qs) = add-if off on q qs (unasked ns t q)

    add-if : (off on : Nat) → Question n → List (Question n) → Bool → Certificate n
    add-if off on q qs true  = adding off on q qs
    add-if off on q qs false = add off (on + known ns t q) qs

  -- All pairs are known.
  turn : Nat → List (Four n) → List (Question n) → Certificate n
  turn off (f ∷ _) _  = refused f
  turn off []      qs = add off (all-singles ns) qs

  mutual

    compared : Nat → List (Stop n) → Certificate n
    compared off []                 = from (all-groups t)
      where
      from : Groups 4 (Var n) → Certificate n
      from g = turn off (fours-in g) (triples-in g)
    compared off (compare a b ∷ ws) = compare-if off a b ws (unasked ns t (pair a b))
    compared off (survey i ms ∷ ws) = surveyed off ws (fours-with i ms)

    compare-if : Nat → (a b : Var n) → List (Stop n) → Bool → Certificate n
    compare-if off a b ws true  = pairing off a b ws
    compare-if off a b ws false = compared (off + known ns t (pair a b)) ws

    surveyed : Nat → List (Stop n) → List (Four n) → Certificate n
    surveyed off ws []      = compared off ws
    surveyed off ws (f ∷ _) = refused f

  up-to-date : Certificate n → Certificate n
  up-to-date (pairing off a b ws)  = compared off (compare a b ∷ ws)
  up-to-date (adding off on q qs)  = add off on (q ∷ qs)
  up-to-date (counted u)           = counted u
  up-to-date (refused f)           = refused f

  certificate : Certificate n
  certificate = compared 0 (whole-walk n)

number-of : Certificate n → Maybe Nat
number-of (pairing _ _ _ _) = nothing
number-of (adding _ _ _ _)  = nothing
number-of (counted u)       = just u
number-of (refused _)       = nothing

pairs-ahead : List (Stop n) → List (Asked n)
pairs-ahead []                 = []
pairs-ahead (compare a b ∷ ws) = plain (pair a b) ∷ pairs-ahead ws
pairs-ahead (survey _ _ ∷ ws)  = pairs-ahead ws

-- In the first walk only pairs are asked for. The client asks again when it is through with them.
asks-for : Certificate n → List (Asked n)
asks-for (pairing _ a b ws) = plain (pair a b) ∷ pairs-ahead ws
asks-for (adding _ _ q qs)  = every plain (q ∷ qs)
asks-for (counted _)        = []
asks-for (refused _)        = []

------------------------------------------------------------------------
-- 3. CA33F's client with it

module Stopping (which : Choice n) (group : Nat) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (steps : List Step) (period : Maybe Nat) where

  open Certified {R = Step} (worth ns) (bounds-of which group ns) (in-round which group ns) (one-then-tail which group ns) period
                 (Answer.learn meet number xs ns) (λ t → up-to-date ns (ledger t)) number-of asks-for public

  start : Hints n → Client
  start zs = from (with-zeros zs (fresh ns))
    where
    from : Ledger n → Client
    from t = opened steps (with-ledger t 0 0 , certificate ns t)

  -- What it knows now
  ledger-now : Client → Ledger n
  ledger-now c = ledger (fst (ledger-of c))

  certificate-now : Client → Certificate n
  certificate-now c = snd (ledger-of c)

-- For blocks: the pairs `tried` are tested, and no solve is paid for that.
module _ (which : Choice n) (group : Nat) (way : Way j) (tried : Hints n) (steps : List Step) (period : Maybe Nat) where

  after-parts : List Nat → Family (Block j) n → Limits
  after-parts parts as = from (each tuples as) (Zeros.proved way as tried)
    where
    from : Family Nat n → Hints n → Limits
    from ns zs = C.best (fst (C.add-all parts (C.start zs , 0)))
      where
      module C = Stopping which group joint tuples as ns steps period
