{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36G, the part that runs: CA35G's agenda, but only with triples that can have a mass, and from a table that holds nothing else.
--
-- CA35G has a place for each three blocks, whether or not a forest asks for them, and goes through all places once for each forest. Here a triple
-- with an empty pair is left out when it is asked for: the masses of all pairs are known by then, and if one of its pairs has no mass
-- in any term, the triple has none either. The others are kept in chains that end behind the last one that was asked for.
--   What comes after the agenda is CA35G's: its rows, its budget, its limits.
module CA36G.Sparse where

open import Kics.Base
open import CA13H.Language using (Var)
open import CA27F.Union using (Block)
open import CA29D.Forest using (Family)
open import CA30E.Plan using (Plan)
open import CA33G.Sum using (Terms ; map)
open import CA34G.Forests
open import CA35G.Refining

private variable
  j n : Nat

------------------------------------------------------------------------
-- 1. Chains

-- One step for each name, the newest one first. Behind the end there is nothing.
data Along (Y : Set) : Set where
  end  : Along Y
  past : Along Y → Along Y
  here : Y → Along Y → Along Y

Ones Twos Threes : Set
Ones   = Along (List Nat)
Twos   = Along Ones
Threes = Along Twos

found-one : Var n → Ones → List Nat
found-one {n = suc n} _       end         = []
found-one {n = suc n} (inl _) (past _)    = []
found-one {n = suc n} (inl _) (here us _) = us
found-one {n = suc n} (inr a) (past xs)   = found-one a xs
found-one {n = suc n} (inr a) (here _ xs) = found-one a xs

-- The second name counts from the first one on, and so does the third from the second one on.
found-two : Var n → Var n → Twos → List Nat
found-two {n = suc n} _       _       end         = []
found-two {n = suc n} (inl _) b       (past _)    = []
found-two {n = suc n} (inl _) b       (here xs _) = found-one b xs
found-two {n = suc n} (inr a) (inr b) (past D)    = found-two a b D
found-two {n = suc n} (inr a) (inr b) (here _ D)  = found-two a b D
found-two {n = suc n} (inr a) (inl _) _           = []

found-three : Var n → Var n → Var n → Threes → List Nat
found-three {n = suc n} _       _       _       end        = []
found-three {n = suc n} (inl _) b       c       (past _)   = []
found-three {n = suc n} (inl _) b       c       (here D _) = found-two b c D
found-three {n = suc n} (inr a) (inr b) (inr c) (past T)   = found-three a b c T
found-three {n = suc n} (inr a) (inr b) (inr c) (here _ T) = found-three a b c T
found-three {n = suc n} (inr a) (inr b) (inl _) _          = []
found-three {n = suc n} (inr a) (inl _) c       _          = []

found : Three n → Threes → List Nat
found (three-of a b c) = found-three a b c

module _ (f : List Nat → List Nat) where

  put-one : Var n → Ones → Ones
  put-one {n = suc n} (inl _) end         = here (f []) end
  put-one {n = suc n} (inl _) (past xs)   = here (f []) xs
  put-one {n = suc n} (inl _) (here u xs) = here (f u) xs
  put-one {n = suc n} (inr a) end         = past (put-one a end)
  put-one {n = suc n} (inr a) (past xs)   = past (put-one a xs)
  put-one {n = suc n} (inr a) (here u xs) = here u (put-one a xs)

  put-two : Var n → Var n → Twos → Twos
  put-two {n = suc n} (inl _) b       end         = here (put-one b end) end
  put-two {n = suc n} (inl _) b       (past D)    = here (put-one b end) D
  put-two {n = suc n} (inl _) b       (here xs D) = here (put-one b xs) D
  put-two {n = suc n} (inr a) (inr b) end         = past (put-two a b end)
  put-two {n = suc n} (inr a) (inr b) (past D)    = past (put-two a b D)
  put-two {n = suc n} (inr a) (inr b) (here xs D) = here xs (put-two a b D)
  put-two {n = suc n} (inr a) (inl _) D           = D

  put-three : Var n → Var n → Var n → Threes → Threes
  put-three {n = suc n} (inl _) b       c       end        = here (put-two b c end) end
  put-three {n = suc n} (inl _) b       c       (past T)   = here (put-two b c end) T
  put-three {n = suc n} (inl _) b       c       (here D T) = here (put-two b c D) T
  put-three {n = suc n} (inr a) (inr b) (inr c) end        = past (put-three a b c end)
  put-three {n = suc n} (inr a) (inr b) (inr c) (past T)   = past (put-three a b c T)
  put-three {n = suc n} (inr a) (inr b) (inr c) (here D T) = here D (put-three a b c T)
  put-three {n = suc n} (inr a) (inr b) (inl _) T          = T
  put-three {n = suc n} (inr a) (inl _) c       T          = T

  put : Three n → Threes → Threes
  put (three-of a b c) = put-three a b c

------------------------------------------------------------------------
-- 2. Which triples can have a mass

no-mass : List Nat → Bool
no-mass []            = true
no-mass (zero ∷ ks)   = no-mass ks
no-mass (suc _ ∷ _)   = false

module _ (t : Table (List Nat) n) where

  empty-pair : Var n → Var n → Bool
  empty-pair a b = no-mass (pair-at (singles t) (pairs t) a b)

  -- One pair without a mass in any term is enough. The other pairs aren't looked at then.
  free worth : Three n → Bool
  free (three-of a b c) = if-so (empty-pair a b) true (if-so (empty-pair a c) true (empty-pair b c))
  worth w = if-so (free w) false true

  -- What a forest asks for, with the members in order, without what is free
  wanted : List (Three n) → List (Three n)
  wanted []       = []
  wanted (w ∷ ws) = if-worth (worth (sorted w)) (sorted w) (wanted ws)
    where
    if-worth : Bool → Three n → List (Three n) → List (Three n)
    if-worth true  w ws = w ∷ ws
    if-worth false w ws = ws

------------------------------------------------------------------------
-- 3. The agenda

-- One more use by the forest with this number
bump : Nat → List Nat → List Nat
bump zero    us = suc (first us) ∷ rest us
bump (suc k) us = first us ∷ bump k (rest us)

note : Nat → List (Three n) → Threes → Threes
note k []       T = T
note k (w ∷ ws) T = put (bump k) w (note k ws T)

notes : Nat → List (List (Three n)) → Threes
notes k []         = end
notes k (ws ∷ wss) = note k ws (notes (suc k) wss)

-- In the order in which they come, each one the first time. Then its place is emptied.
gather    : List (Three n) → Threes → List (Item n)
gather-if : Three n → List Nat → List (Three n) → Threes → List (Item n)
gather []       T = []
gather (w ∷ ws) T = gather-if w (found w T) ws T
gather-if w []       ws T = gather ws T
gather-if w (u ∷ us) ws T = item w (u ∷ us) ∷ gather ws (put (λ _ → []) w T)

one-list : {A : Set} → List (List A) → List A
one-list []         = []
one-list (xs ∷ xss) = xs ++ one-list xss

sparse : Table (List Nat) n → List (Plan 0 n) → List (Item n)
sparse t Ps = by (map (λ P → wanted t (asked-by P)) Ps)
  where
  by : List (List (Three _)) → List (Item _)
  by wss = gather (one-list wss) (notes 0 wss)

------------------------------------------------------------------------
-- 4. The beginning, as CA35G's. From there on CA35G's `refine` takes a budget.

starting : Nat → Table (List Nat) n → State n
starting {n} k t = by (own-plans k (λ ks → ks) t)
  where
  by : List (Plan 0 n) → State n
  by Ps = state (first-rows Ps (λ ks → ks) t) (sparse t (shared-plan t ∷ Ps)) 0

started : Terms j → Family (Block j) n → State n
started Ps as = starting (length Ps) (known Ps as)

-- First the whole shared lower limit
shared-first : Terms j → Family (Block j) n → State n
shared-first Ps as = by (started Ps as)
  where
  by : State _ → State _
  by S = refine (mass-of Ps as) (until-first (ahead S)) S
