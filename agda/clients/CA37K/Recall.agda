{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37K, the part that runs: an upper limit that remembers which earlier blocks were taken together.
--
-- CA32D takes off for each block what some earlier ones hold of it for certain, and CA36K found that one more answer can make the choice of these worse.
-- Here each look notes, by name, which choice is used for each block. The next look works out the gain of the noted choice and of the new one,
-- both with the answers of today, and uses the better one. That one is remembered.
--   A look that never happened leaves nothing to remember. If a new pair changes the plan, the names are looked for among the earlier blocks of the new
-- plan, and those that aren't there are left out. So the limit is safe with any names.
module CA37K.Recall where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose)
open import CA13H.Language using (Var)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (everyone ; same)
open import CA30E.Plan using (_⊹_ ; in-order ; parts)
open import CA30R.Ledger
open import CA31D.Two using (Near ; near ; possible ; discount-of)
open import CA31R.Client using (narrower)
open import CA32D.Many using (Choice ; kept ; gain)

private variable
  m n : Nat

-- For each earlier block that shares something with X, whether it was taken
Note : Nat → Set
Note n = List (Var n × Bool)

noted : List Bool → List (Near n) → Note n
noted bs       []             = []
noted []       ((a , _) ∷ as) = (a , false) ∷ noted [] as
noted (b ∷ bs) ((a , _) ∷ as) = (a , b) ∷ noted bs as

flag : Note n → Var n → Bool
flag []             a = false
flag ((b , f) ∷ ws) a = choose (same a b) f (flag ws a)

-- The remembered choice, for the earlier blocks of today. As long as both lists have the same names, they are read side by side. A name that isn't in
-- its old place is looked for.
again : (whole rest : Note n) → List (Near n) → List Bool
again whole rest           []             = []
again whole []             ((a , _) ∷ as) = flag whole a ∷ again whole [] as
again whole ((b , f) ∷ ws) ((a , _) ∷ as) = choose (same a b) f (flag whole a) ∷ again whole ws as

------------------------------------------------------------------------
-- One block

-- Which ones are taken together, and what they hold of the block at least
record Taken : Set where
  constructor taken
  field
    marks : List Bool
    worth : Nat
open Taken public

valued : Ledger n → List (Near n) → List Bool → Taken
valued t as bs = taken bs (gain (possible t) (kept bs as))

-- If both are worth the same, the remembered one stays.
better : Taken → Taken → Taken
better old new = choose (worth new ≤ᵇ worth old) old new

module _ (which : Choice n) (t : Ledger n) where

  used : Note n → List (Near n) → Taken
  used old as = better (valued t as (again old old as)) (valued t as (which (possible t) as))

------------------------------------------------------------------------
-- All blocks

-- What a look finds for the first m blocks of the plan: what is taken off, and the notes, each beside the block that it is for
record Found (n m : Nat) : Set where
  constructor found
  field
    saved : Nat
    notes : Family (Var n × Note n) m
open Found public

with-next : (discount : Nat) → Found n m → Var n → List (Near n) → Taken → Found n (suc m)
with-next e (found s M) x as c = found (s + larger e (worth c)) (M , (x , noted (marks c) as))

-- The note for x. `for-one`: where they are if the plan is the same
search : Family (Var n × Note n) m → Var n → Note n
search {m = zero}  _              x = []
search {m = suc m} (M , (y , ns)) x = choose (same x y) ns (search M x)

for-one : Family (Var n × Note n) m → Var n → Var n × Note n → Note n
for-one whole x (y , ns) = choose (same x y) ns (search whole x)

Memory : Nat → Set
Memory n = Family (Var n × Note n) (0 ⊹ n)

module _ (which : Choice n) (t : Ledger n) (whole : Memory n) where

  along : Family (Var n) m → Family (Var n × Note n) m → Found n m
  along {zero}  _        _       = found 0 tt
  along {suc m} (ps , x) (M , r) = from (near t ps x)
    where
    from : List (Near n) → Found n (suc m)
    from as = with-next (discount-of t as) (along ps M) x as (used which t (for-one whole x r) as)

nothing-for : Family (Var n) m → Family (Var n × Note n) m
nothing-for {m = zero}  _        = tt
nothing-for {m = suc m} (ps , x) = nothing-for ps , (x , [])

-- Nothing is remembered yet.
nothing-yet : Ledger n → Memory n
nothing-yet {n} t = nothing-for (in-order (planned t) (everyone n))

------------------------------------------------------------------------
-- A look

record Look (n : Nat) : Set where
  constructor look-is
  field
    between : Limits
    memory : Memory n
open Look public

module _ (which : Choice n) (ns : Family Nat n) where

  recalled : Memory n → Ledger n → Look n
  recalled M t = by (planned t)
    where
    by : _ → Look n
    by P = to (along which t M (in-order P (everyone n)) M)
      where
      to : Found n (0 ⊹ n) → Look n
      to (found s M′) = look-is (from-to (lowest (limits-with ns t P)) (parts ns - s)) M′

  -- The best of all looks is kept beside it.
  looked : Look n → Ledger n → Look n
  looked (look-is k M) t = to (recalled M t)
    where
    to : Look n → Look n
    to (look-is k′ M′) = look-is (narrower k k′) M′
