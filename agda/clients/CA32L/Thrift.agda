{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32L, the part that runs: CA31L's families with another way to clear. A clear names the
-- sessions that give up a part of their common index. It happens only if no other session
-- keeps that index and if the smaller one has fewer places. So it always gives places back,
-- and needs no room. Then all members have the smaller index together. Otherwise nothing is
-- changed, and nobody gets a copy.
--
-- Everything else is CA31L's, also its own clear, by which one member goes apart. No proof is here.
module CA32L.Thrift where

open import Kics.Base
open import CA13D.Arithmetic using (_≤ᵇ_)
open import CA14C.Program using (map)
open import CA28Q.Bounded using (Bounded ; evict)
open import CA29I.Pool using (among)
open import CA30K.Pool using (Question ; Live ; live ; taken ; is ; Tagged ; tagged ; Command ; open-new ; fork ; lookup ; release ; clear ; cleared ; declined ; no-session)
open import CA31L.Common public

private variable
  A : Set

------------------------------------------------------------------------
-- 1. What is asked

data Act (A : Set) : Set where
  each     : Command A → Act A                       -- as in CA31L
  together : Nat → List Nat → List Bool → Act A      -- this session and those give up a part of its index

-- A history whose clears happen only if they give places back
thrifty : Command A → Act A
thrifty (clear n bs) = together n [] bs
thrifty c            = each c

-- What CA31L would be asked
as-command : Act A → Command A
as-command (each c)          = c
as-command (together n _ bs) = clear n bs

------------------------------------------------------------------------
-- 2. Who keeps an index

-- One for a session that has the index and isn't among those that give it up
keeps    : List Nat → Nat → Member A → Nat
keeps-if : Bool → Bool → Nat
keeps ns j U = keeps-if (is j (entry-of U)) (among (called U) ns)
keeps-if true  false = 1
keeps-if true  true  = 0
keeps-if false _     = 0

-- So many references are left when those sessions have given up theirs.
keepers : List Nat → Nat → List (Member A) → Nat
keepers ns j []       = 0
keepers ns j (U ∷ Us) = keeps ns j U + keepers ns j Us

data Clearing : Set where
  left frees : Clearing

clearing-if : Bool → Clearing
clearing-if true  = frees
clearing-if false = left

-- So many keepers, and so many places before and after. The places are looked at only if there
-- is no keeper.
clearing : (keepers used after : Nat) → Clearing
clearing zero    u u′ = clearing-if (suc u′ ≤ᵇ u)
clearing (suc _) u u′ = left

------------------------------------------------------------------------
-- 3. Commands

module _ {A : Set} where

  private
    Found : Set
    Found = Member A × List (Member A)

  -- The smaller index goes to all members that had the larger one, and to those that had none.
  given-back : (s b x i : Nat) → Clearing → (n : Nat) (q : Question A) → (S S′ : Bounded A (Question.width q)) → (family entry : Nat) → List (Member A) → Told A
  given-back s b x i left  n q S S′ f j Ms = cleared , commons s b x i (member (tagged (live n q S) (just j)) f ∷ Ms)
  given-back s b x i frees n q S S′ f j Ms = cleared , commons s b x (suc i) (member (tagged (live n q S′) (just i)) f ∷ map (given f (just j) q S′ i) Ms)

  together-in : (s b x i : Nat) → List Nat → List Bool → Found → Told A
  together-in s b x i ns bs (M@(member (tagged (live n q S) nothing) f) , Ms) = cleared , commons s b x i (M ∷ Ms)
  together-in s b x i ns bs (member (tagged (live n q S) (just j)) f , Ms)    = go (evict bs S)
    where
    go : Bounded A (Question.width q) → Told A
    go S′ = given-back s b x i (clearing (keepers ns j Ms) (Bounded.used S) (Bounded.used S′)) n q S S′ f j Ms

  on-together : (s b x i : Nat) → List Nat → List Bool → List (Member A) → Maybe Found → Told A
  on-together s b x i ns bs all nothing  = declined no-session , commons s b x i all
  on-together s b x i ns bs all (just F) = together-in s b x i ns bs F

  act : Act A → Commons A → Told A
  act (each c)           P                     = told c P
  act (together n ns bs) (commons s b x i all) = on-together s b x i ns bs all (taken called n all)

  acts : List (Act A) → Commons A → List (Told A)
  acts []       P = []
  acts (a ∷ as) P = go (act a P)
    where
    go : Told A → List (Told A)
    go (o , P′) = (o , P′) ∷ acts as P′
