{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21M, what runs: some of the payments of CA11H's query, and its status by CA19H's
-- rule.
--
-- CA19G's walk returns its payments and its status in one value. To join two such values it
-- has to have both. So the first payment is there only when the whole tree was walked.
-- `Lazily.list` makes the same walk with the same tools, and returns the payments alone. A
-- second branch is walked only if somebody asks for what comes behind the first.
module CA21M.Client where

open import Kics.Base
open import Kics.Runtime using (ID; Decisions; decided; Status; Tree; ret; choice; fail)
open import Kics.Types using (pairᴸ; observePair)
open import CA11H.Workload using (tied; tree)
open import CA15E.Prune
open import CA18B.Syntax using (Guard)
open import CA18B.Hints using (size; items)
open import CA18B.Payment using (payment; ones; twos; numbers; keys-of)
open import CA19G.Tools using (Result; result; Tools; tools; find-all; module Hints)
open import CA19G.Payment using (asked)
open import CA19H.Rule using (rule)
open import Meaning.Demand using (Ctx)

infixr 5 _then_
_then_ : {A : Set} → List A → List A → List A
[]       then ys = ys
(x ∷ xs) then ys = x ∷ (xs then ys)

module Lazily {Γ : Ctx} {ks : List ID} (T : Tools Γ ks) (k : Nat) {A : Set} where

  list  : Nat → Decisions → Known (size ks) → Hinted (size ks) A → List A
  listC : Maybe Bool → Nat → Decisions → Known (size ks) → ID → Hinted (size ks) A → Hinted (size ks) A → List A
  listE : Checked (size ks) → Nat → Decisions → Hinted (size ks) A → List A
  list m δ s (ret v)        = v ∷ []
  list m δ s (choice i l r) = listC (decided i δ) m δ s i l r
  list m δ s fail           = []
  list m δ s (under cs h)   = listE (check (size ks) k s cs) m δ h
  listC (just false) m       δ s i l r = list m δ s l
  listC (just true)  m       δ s i l r = list m δ s r
  listC nothing      zero    δ s i l r = []
  listC nothing      (suc m) δ s i l r =
    listE (check (size ks) k s (find-all T i false)) m ((i , false) ∷ δ) l then
    listE (check (size ks) k s (find-all T i true))  m ((i , true) ∷ δ) r
  listE refuted     m δ h = []
  listE (open-as s) m δ h = list m δ s h

-- The payments one after the other, with CA19G's index and without its ranges
payments : (t b c k m : Nat) → List (Nat × Nat)
payments t b c k m = with-keys (keys-of b c)
  where
  with-keys : List ID → List (Nat × Nat)
  with-keys ks = Lazily.list T k m [] (nothing-known (size ks)) (Hints.itemsᵀ T (numbers t b c) (observePair (pairᴸ (ones b) (twos c))) (just t) (items (Guard.sum payment)))
    where
    T : Tools (Guard.scope payment) ks
    T = tools true false (numbers t b c) ks

-- The same payments from CA19G's walk
listed-in : {A : Set} → Result A → List A
listed-in (result xs _) = xs

at-once : (t b c k m : Nat) → List (Nat × Nat)
at-once t b c k m = listed-in (asked true false t b c k m)

-- The reference's search in the same way, without hints or solver: its payments alone, one
-- after the other. It shows what is gained by this and what by pruning.
plain  : {A : Set} → Nat → Decisions → Tree A → List A
plainC : {A : Set} → Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → List A
plain m δ (ret v)        = v ∷ []
plain m δ (choice i l r) = plainC (decided i δ) m δ i l r
plain m δ fail           = []
plainC (just false) m       δ i l r = plain m δ l
plainC (just true)  m       δ i l r = plain m δ r
plainC nothing      zero    δ i l r = []
plainC nothing      (suc m) δ i l r = plain m ((i , false) ∷ δ) l then plain m ((i , true) ∷ δ) r

unpruned : (t b c m : Nat) → List (Nat × Nat)
unpruned t b c m = plain m [] (tree tied t b c)

------------------------------------------------------------------------
-- A page: `n` payments behind the first `i`

drop take : {A : Set} → Nat → List A → List A
drop zero    xs       = xs
drop (suc i) []       = []
drop (suc i) (x ∷ xs) = drop i xs
take zero    xs       = []
take (suc n) []       = []
take (suc n) (x ∷ xs) = x ∷ take n xs

page : {A : Set} → (i n : Nat) → List A → List A
page i n xs = take n (drop i xs)

data Reply : Set where
  reply : List (Nat × Nat) → Status → Reply

some : (i n t b c k m : Nat) → Reply
some i n t b c k m = reply (page i n (payments t b c k m)) (rule b c m)

-- A control: the same reply, but the list is followed to its end before the page is given.
to-the-end : {A B : Set} → List A → B → B
to-the-end []       b = b
to-the-end (_ ∷ xs) b = to-the-end xs b

strictly : (i n t b c k m : Nat) → Reply
strictly i n t b c k m = whole (payments t b c k m)
  where
  whole : List (Nat × Nat) → Reply
  whole xs = reply (to-the-end xs (page i n xs)) (rule b c m)
