{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27O, closed cases, computed by Agda: the installed client beside the two modes, on
-- the shapes that the brief names.
module CA27O.Controls where

open import Kics.Base
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; ∅; _▸_; nat; _⊗_; Exp)
open import Search.Programs using (numᴸ)
open import CA15E.Prune using (Told; not-known) renaming (it-is to told-is)
open import CA18B.Hints using (size)
open import CA19F.Program using (Point; keys-of)
open import CA19F.Package using (Offer; Route; hints-for; plain; route; tree)
import CA19F.Client as Client
open import CA19F.Queries using (wider-offer; bundle-offer; area-offer)
open import CA20F.Judge using (Verdict; it-is; unknown; too-little-fuel)
open import CA20F.Support using (support)
open import CA20F.Use using (all-draws; the-sum's)
open import CA22O.Use using (Indexes; indexes)
open import CA25A.Use using (safe-keys)
open import CA27O.Queries
open import CA27O.Use
open import CA27O.Right

two : Nat → Nat → Envᴸ (∅ ▸ nat ▸ nat)
two a b = (tt , numᴸ a) , numᴸ b

three : Nat → Nat → Nat → Envᴸ (∅ ▸ nat ▸ nat ▸ nat)
three a b c = two a b , numᴸ c

four : Nat → Nat → Nat → Nat → Envᴸ (∅ ▸ nat ▸ nat ▸ nat ▸ nat)
four a b c d = three a b c , numᴸ d

with-both : Indexes
with-both = indexes true true

little : Verdict
little = unknown too-little-fuel

module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (m : Nat) (o : Offer e f) (γ : Envᴸ Δ) where

  -- The status of the ordinary search. What is told of it: by the installed client, by the
  -- exact mode and by the improved one.
  told-by : Status × (Told × Verdict × Verdict)
  told-by = status (search m [] (tree o [] γ)) ,
    (snd (Client.ask-quick 99 m o [] γ) , snd (reply 99 m by-index with-both o [] γ all-draws) , snd (reply 99 m by-index with-both o [] γ the-sum's))

  answers-by : List (Nat × Nat) × List (Nat × Nat)
  answers-by = fst (Client.ask-quick 99 m o [] γ) , fst (reply 99 m by-index with-both o [] γ the-sum's)

-- How many keys all draws have, the sum has, and the repaired list has
keys-at : Route → Nat × Nat × Nat
keys-at (hints-for t P) = size (keys-of P) , size (support P) , size (safe-keys P)
keys-at plain           = 0 , 0 , 0

------------------------------------------------------------------------
-- 1. A draw that nothing uses: the exact mode adds a reason, and the improved one a status.

unused : told-by 6 wider-offer (four 4 2 4 2) ≡ (exhausted , (not-known , little , it-is exhausted))
unused = refl

unused-less : told-by 5 wider-offer (four 4 2 4 2) ≡ (cut , (not-known , little , little))
unused-less = refl

unused-answers : answers-by 6 wider-offer (four 4 2 4 2) ≡ ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ [] , (4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ [])
unused-answers = refl

------------------------------------------------------------------------
-- 2. x, y, x: the sum's list begins with the key of `y`. One key moves to the front, and
-- none is added. For one draw each, that makes it the list of all draws.

first-key : Route → List ID × List ID × List ID
first-key (hints-for t P) = first (keys-of P) , first (support P) , first (safe-keys P)
  where
  first : List ID → List ID
  first []       = []
  first (i ∷ is) = i ∷ []
first-key plain           = [] , [] , []

-- Is the first key of the sum's list, and of the repaired one, the first of all draws?
as-in-front : Route → Bool × Bool
as-in-front r = by (first-key r)
  where
  same : List ID → List ID → Bool
  same (i ∷ _) (j ∷ _) = sameID i j
  same []      []      = true
  same _       _       = false
  by : List ID × List ID × List ID → Bool × Bool
  by (ds , ss , rs) = same ds ss , same ds rs

around-moves : as-in-front (route around-offer [] (three 3 1 1)) ≡ (false , true)
around-moves = refl

around-keys : keys-at (route around-offer [] (three 3 1 1)) ≡ (2 , 2 , 2)
around-keys = refl

around-cut : told-by 1 around-offer (three 3 1 1) ≡ (cut , (told-is cut , it-is cut , it-is cut))
around-cut = refl

around-ends : told-by 2 around-offer (three 3 1 1) ≡ (exhausted , (told-is exhausted , it-is exhausted , it-is exhausted))
around-ends = refl

around-answers : answers-by 2 around-offer (three 3 1 1) ≡ ((1 , 1) ∷ [] , (1 , 1) ∷ [])
around-answers = refl

------------------------------------------------------------------------
-- 3. An empty sum. If its test can't be paid nothing is skipped, and all know the status.

due : told-by 1 nothing-due-offer (two 0 2) ≡ (cut , (told-is cut , it-is cut , it-is cut))
due = refl

not-due : told-by 0 nothing-due-offer (two 1 2) ≡ (exhausted , (told-is exhausted , it-is exhausted , it-is exhausted))
not-due = refl

empty-keys : keys-at (route nothing-due-offer [] (two 0 2)) ≡ (2 , 0 , 1)
empty-keys = refl

-- A sum whose draws have no keys. The solver has one key more and refutes the test.
no-keys : told-by 0 wider-offer (four 1 3 0 0) ≡ (exhausted , (not-known , little , it-is exhausted))
no-keys = refl

------------------------------------------------------------------------
-- 4. Keys on different branches. There are three, and no way meets more than two. The search
-- ends with fuel for two, and nobody is told so.

branches : told-by 2 forked-offer (three 2 1 1) ≡ (exhausted , (not-known , little , little))
branches = refl

branches-enough : told-by 3 forked-offer (three 2 1 1) ≡ (exhausted , (told-is exhausted , it-is exhausted , it-is exhausted))
branches-enough = refl

branches-keys : keys-at (route forked-offer [] (three 2 1 1)) ≡ (3 , 3 , 3)
branches-keys = refl

-- The same with a draw up to another one
dependent : told-by 3 bundle-offer (three 2 0 0) ≡ (exhausted , (not-known , little , little))
dependent = refl

------------------------------------------------------------------------
-- 5. Without a package everybody does the ordinary search.
no-package : told-by 2 area-offer (three 1 1 1) ≡ (exhausted , (told-is exhausted , it-is exhausted , it-is exhausted))
no-package = refl
