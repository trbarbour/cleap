{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34L, CA33S's pool in which each wish is written in its normal form. Nothing else is
-- new: a command that asks for a part is rewritten for the index that its session has, and
-- CA33S's pool answers. So a history with normal ways is a history of CA33S's pool, for other
-- commands (`as-written`), and everything that is proved there for all histories holds here.
--
-- A wish is about one version, and the index of a version never changes: a lookup that adds
-- places and a clear that takes some give the index a new version, and the wishes about the
-- old one end. So the normal form is worked out once, and holds as long as the wish.
module CA34L.Tidy where

open import Kics.Base
open import Kics.Bag using (trans ; cong)
open import CA27G.Index using (Session ; session)
open import CA28Q.Bounded using (Bounded)
open import CA30K.Pool using (live ; tagged ; Command ; open-new ; fork ; lookup ; release ; clear)
open import CA31L.Common using (Member ; member)
open import CA33S.Agree using (onward-is)
open import CA33S.Wished
open import CA34L.Normal using (normal ; walk)

private variable
  A : Set
  m : Nat

------------------------------------------------------------------------
-- 1. The normal way in the index of one session

normal-in : Session A m → List Bool → List Bool
normal-in {m = m} (session _ _ fs t) bs = normal m fs t bs

normal-of : Member A → List Bool → List Bool
normal-of (member (tagged (live _ _ S) _) _) bs = normal-in (Bounded.index S) bs

-- How many places the walk to it passes
walk-in : Session A m → List Bool → Nat
walk-in {m = m} (session _ _ fs t) bs = walk m fs t bs

-- A name that no session has gets the way as it is; the pool declines.
normal-for : Maybe (Member A) → List Bool → List Bool
normal-for nothing  bs = bs
normal-for (just M) bs = normal-of M bs

------------------------------------------------------------------------
-- 2. The pool

-- What a command walks to write its way
walk-of : Command A → Heeding A → Nat
walk-of (clear n bs) (heeding P _) = go (find (Named.sessions (Grouped.pool P)) (path n))
  where
  go : Maybe (Member _) → Nat
  go nothing                                    = 0
  go (just (member (tagged (live _ _ S) _) _)) = walk-in (Bounded.index S) bs
walk-of _            _             = 0

tidied : Command A → Heeding A → Command A
tidied (clear n bs) (heeding P _) = clear n (normal-for (find (Named.sessions (Grouped.pool P)) (path n)) bs)
tidied (open-new q) _             = open-new q
tidied (fork n)     _             = fork n
tidied (lookup n k) _             = lookup n k
tidied (release n)  _             = release n

module _ {A : Set} where

  tidy-step : Command A → Heeding A → Ledger → Said A
  tidy-step c V L = by-wish (tidied c V) V L

  tidy : List (Command A) → Heeding A → Ledger → List (Said A)
  tidy []       V L = []
  tidy (c ∷ cs) V L = onward (tidy cs) (tidy-step c V L)

  -- The commands as they are handed to CA33S's pool
  written : List (Command A) → Heeding A → Ledger → List (Command A)
  written []       V L = []
  written (c ∷ cs) V L = go (tidy-step c V L)
    where
    go : Said A → List (Command A)
    go ((_ , V′) , L′) = tidied c V ∷ written cs V′ L′

  as-written : (cs : List (Command A)) (V : Heeding A) (L : Ledger) → tidy cs V L ≡ wished (written cs V L) V L
  as-written []       V L = refl
  as-written (c ∷ cs) V L = trans (onward-is (tidy cs) r) (trans (cong (r ∷_) (as-written cs (snd (fst r)) (snd r))) (back (onward-is (wished (written cs (snd (fst r)) (snd r))) r)))
    where
    r = tidy-step c V L
    back : {X : Set} {x y : X} → x ≡ y → y ≡ x
    back refl = refl
