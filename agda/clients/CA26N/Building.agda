{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26N, a priced record that is given up when it gets too large. The room is a number of
-- entries, one for each answer of the tree. An answer that finds no room ends the building, and
-- nothing after it is searched. What was built until then isn't handed out.
module CA26N.Building where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime
open import CA20L.Priced
open import CA24N.Reach using (size)

private variable
  A B X : Set

data Built (X : Set) : Set where
  full : Built X
  fits : Nat → Priced X → Built X       -- the room that is left, and the whole record

then-also : Priced X → Built X → Built X
then-also P full       = full
then-also P (fits r Q) = fits r (beside P Q)

and-then : Built X → (Nat → Built X) → Built X
and-then full       next = full
and-then (fits r P) next = then-also P (next r)

-- One entry
entry : Nat → Nat → X → Built X
entry zero    k x = full
entry (suc r) k x = fits r (priced ((k , x) ∷ []) k)

-- CA20L's `gather` with a room
build  : (Decisions → B → X) → Nat → Nat → Nat → Decisions → Decisions → Tree B → Built X
buildC : (Decisions → B → X) → Maybe Bool → Nat → Nat → Nat → Decisions → Decisions → ID → Tree B → Tree B → Built X
build f r n k own δ (ret b)        = entry r k (f own b)
build f r n k own δ (choice i t u) = buildC f (decided i δ) r n k own δ i t u
build f r n k own δ fail           = fits r (priced [] k)
buildC f (just false) r n       k own δ i t u = build f r n k own δ t
buildC f (just true)  r n       k own δ i t u = build f r n k own δ u
buildC f nothing      r zero    k own δ i t u = fits r (priced [] (suc k))
buildC f nothing      r (suc n) k own δ i t u =
  and-then (build f r n (suc k) ((i , false) ∷ own) ((i , false) ∷ δ) t) λ r′ → build f r′ n (suc k) ((i , true) ∷ own) ((i , true) ∷ δ) u

------------------------------------------------------------------------
-- It is the full record if that has room, and nothing of it otherwise.

room-after : Nat → List A → Maybe Nat
room-after r       []       = just r
room-after zero    (_ ∷ xs) = nothing
room-after (suc r) (_ ∷ xs) = room-after r xs

in-room : Maybe Nat → Priced X → Built X
in-room nothing  P = full
in-room (just r) P = fits r P

limited : Nat → Priced X → Built X
limited r P = in-room (room-after r (rows P)) P

private
  then-room : Maybe Nat → List A → Maybe Nat
  then-room nothing  ys = nothing
  then-room (just r) ys = room-after r ys

  room-++ : (r : Nat) (xs ys : List A) → room-after r (xs ++ ys) ≡ then-room (room-after r xs) ys
  room-++ r       []       ys = refl
  room-++ zero    (_ ∷ xs) ys = refl
  room-++ (suc r) (_ ∷ xs) ys = room-++ r xs ys

  limited-beside : (r : Nat) (P Q : Priced X) → and-then (limited r P) (λ r′ → limited r′ Q) ≡ limited r (beside P Q)
  limited-beside r P Q = trans (by (room-after r (rows P))) (cong (λ m → in-room m (beside P Q)) (sym (room-++ r (rows P) (rows Q))))
    where
    also : (m : Maybe Nat) → then-also P (in-room m Q) ≡ in-room m (beside P Q)
    also nothing  = refl
    also (just _) = refl
    by : (m : Maybe Nat) → and-then (in-room m P) (λ r′ → limited r′ Q) ≡ in-room (then-room m (rows Q)) (beside P Q)
    by nothing   = refl
    by (just r′) = also (room-after r′ (rows Q))

  both-same : {b c : Built X} {g h : Nat → Built X} → b ≡ c → ((r : Nat) → g r ≡ h r) → and-then b g ≡ and-then c h
  both-same {b = full}     refl e = refl
  both-same {b = fits r P} refl e = cong (then-also P) (e r)

module _ (f : Decisions → B → X) where

  build-right  : (r n k : Nat) (own δ : Decisions) (t : Tree B) → build f r n k own δ t ≡ limited r (gather f n k own δ t)
  build-rightC : (d : Maybe Bool) (r n k : Nat) (own δ : Decisions) (i : ID) (t u : Tree B) → buildC f d r n k own δ i t u ≡ limited r (gatherC f d n k own δ i t u)
  build-right zero    n k own δ (ret b)    = refl
  build-right (suc r) n k own δ (ret b)    = refl
  build-right r n k own δ (choice i t u)   = build-rightC (decided i δ) r n k own δ i t u
  build-right r n k own δ fail             = refl
  build-rightC (just false) r n       k own δ i t u = build-right r n k own δ t
  build-rightC (just true)  r n       k own δ i t u = build-right r n k own δ u
  build-rightC nothing      r zero    k own δ i t u = refl
  build-rightC nothing      r (suc n) k own δ i t u = trans
    (both-same (build-right r n (suc k) ((i , false) ∷ own) ((i , false) ∷ δ) t) (λ r′ → build-right r′ n (suc k) ((i , true) ∷ own) ((i , true) ∷ δ) u))
    (limited-beside r (gather f n (suc k) ((i , false) ∷ own) ((i , false) ∷ δ) t) (gather f n (suc k) ((i , true) ∷ own) ((i , true) ∷ δ) u))

-- A record with no more entries than there is room for is never given up.
room-enough : (xs : List A) (r : Nat) → room-after (size xs + r) xs ≡ just r
room-enough []       r = refl
room-enough (_ ∷ xs) r = room-enough xs r

------------------------------------------------------------------------
-- What it costs. The entries are counted where they are made, also those of a record that is
-- given up. The answer that found no room isn't one of them.

counted-entry : Nat → Nat → X → Nat × Built X
counted-entry zero    k x = 0 , full
counted-entry (suc r) k x = 1 , fits r (priced ((k , x) ∷ []) k)

counted-then : Nat × Built X → (Nat → Nat × Built X) → Nat × Built X
counted-then (c , full)     next = c , full
counted-then (c , fits r P) next = plus (next r)
  where
  plus : _ → _
  plus (d , b) = c + d , then-also P b

counting  : (Decisions → B → X) → Nat → Nat → Nat → Decisions → Decisions → Tree B → Nat × Built X
countingC : (Decisions → B → X) → Maybe Bool → Nat → Nat → Nat → Decisions → Decisions → ID → Tree B → Tree B → Nat × Built X
counting f r n k own δ (ret b)        = counted-entry r k (f own b)
counting f r n k own δ (choice i t u) = countingC f (decided i δ) r n k own δ i t u
counting f r n k own δ fail           = 0 , fits r (priced [] k)
countingC f (just false) r n       k own δ i t u = counting f r n k own δ t
countingC f (just true)  r n       k own δ i t u = counting f r n k own δ u
countingC f nothing      r zero    k own δ i t u = 0 , fits r (priced [] (suc k))
countingC f nothing      r (suc n) k own δ i t u =
  counted-then (counting f r n (suc k) ((i , false) ∷ own) ((i , false) ∷ δ) t) λ r′ → counting f r′ n (suc k) ((i , true) ∷ own) ((i , true) ∷ δ) u

entries : (Decisions → B → X) → Nat → Nat → Nat → Decisions → Decisions → Tree B → Nat
entries f r n k own δ t = fst (counting f r n k own δ t)

-- What was made and what is left are the room. A record that was given up has used all of it.
Kept : Nat → Nat × Built X → Set
Kept room (c , full)     = c ≡ room
Kept room (c , fits r P) = (c + r ≡ room) × (c ≡ size (rows P))

private
  +-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  +-assoc zero    b c = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)

  +-zero : (a : Nat) → a + 0 ≡ a
  +-zero zero    = refl
  +-zero (suc a) = cong suc (+-zero a)

  size-++ : (xs ys : List A) → size (xs ++ ys) ≡ size xs + size ys
  size-++ []       ys = refl
  size-++ (_ ∷ xs) ys = cong suc (size-++ xs ys)

  added : {a b c d : Nat} → a ≡ b → c ≡ d → a + c ≡ b + d
  added refl refl = refl

  kept-then : (room : Nat) (x : Nat × Built X) (next : Nat → Nat × Built X) → Kept room x → ((r : Nat) → Kept r (next r)) → Kept room (counted-then x next)
  kept-then room (c , full)     next e       all = e
  kept-then room (c , fits r P) next (e , s) all = by (next r) (all r)
    where
    by : (y : Nat × Built _) → Kept r y → Kept room (counted-then (c , fits r P) (λ _ → y))
    by (d , full)      q       = trans (cong (c +_) q) e
    by (d , fits r′ Q) (q , z) = trans (+-assoc c d r′) (trans (cong (c +_) q) e) , trans (added s z) (sym (size-++ (rows P) (rows Q)))

  snd-then : (x : Nat × Built X) (next : Nat → Nat × Built X) → snd (counted-then x next) ≡ and-then (snd x) (λ r → snd (next r))
  snd-then (c , full)     next = refl
  snd-then (c , fits r P) next = refl

module _ (f : Decisions → B → X) where

  counted-kept  : (r n k : Nat) (own δ : Decisions) (t : Tree B) → Kept r (counting f r n k own δ t)
  counted-keptC : (d : Maybe Bool) (r n k : Nat) (own δ : Decisions) (i : ID) (t u : Tree B) → Kept r (countingC f d r n k own δ i t u)
  counted-kept zero    n k own δ (ret b)    = refl
  counted-kept (suc r) n k own δ (ret b)    = refl , refl
  counted-kept r n k own δ (choice i t u)   = counted-keptC (decided i δ) r n k own δ i t u
  counted-kept r n k own δ fail             = refl , refl
  counted-keptC (just false) r n       k own δ i t u = counted-kept r n k own δ t
  counted-keptC (just true)  r n       k own δ i t u = counted-kept r n k own δ u
  counted-keptC nothing      r zero    k own δ i t u = refl , refl
  counted-keptC nothing      r (suc n) k own δ i t u = kept-then r (counting f r n (suc k) ((i , false) ∷ own) ((i , false) ∷ δ) t) _
    (counted-kept r n (suc k) ((i , false) ∷ own) ((i , false) ∷ δ) t) (λ r′ → counted-kept r′ n (suc k) ((i , true) ∷ own) ((i , true) ∷ δ) u)

  -- Counting doesn't change what is built.
  counted-same  : (r n k : Nat) (own δ : Decisions) (t : Tree B) → snd (counting f r n k own δ t) ≡ build f r n k own δ t
  counted-sameC : (d : Maybe Bool) (r n k : Nat) (own δ : Decisions) (i : ID) (t u : Tree B) → snd (countingC f d r n k own δ i t u) ≡ buildC f d r n k own δ i t u
  counted-same zero    n k own δ (ret b)    = refl
  counted-same (suc r) n k own δ (ret b)    = refl
  counted-same r n k own δ (choice i t u)   = counted-sameC (decided i δ) r n k own δ i t u
  counted-same r n k own δ fail             = refl
  counted-sameC (just false) r n       k own δ i t u = counted-same r n k own δ t
  counted-sameC (just true)  r n       k own δ i t u = counted-same r n k own δ u
  counted-sameC nothing      r zero    k own δ i t u = refl
  counted-sameC nothing      r (suc n) k own δ i t u = trans (snd-then (counting f r n (suc k) ((i , false) ∷ own) ((i , false) ∷ δ) t) _)
    (both-same (counted-same r n (suc k) ((i , false) ∷ own) ((i , false) ∷ δ) t) (λ r′ → counted-same r′ n (suc k) ((i , true) ∷ own) ((i , true) ∷ δ) u))

  -- No record costs more than the room.
  entries-bounded : (r n k : Nat) (own δ : Decisions) (t : Tree B) → entries f r n k own δ t ≤ r
  entries-bounded r n k own δ t = by (counting f r n k own δ t) (counted-kept r n k own δ t)
    where
    first-part : (c d : Nat) → c ≤ c + d
    first-part zero    d = tt
    first-part (suc c) d = first-part c d
    by : (x : Nat × Built X) → Kept r x → fst x ≤ r
    by (c , full)      e       = subst (c ≤_) e (≤-refl c)
    by (c , fits r′ P) (e , _) = subst (c ≤_) e (first-part c r′)
