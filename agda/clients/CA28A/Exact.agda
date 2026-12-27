{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28A. CA19B took over CA19A's conditions for keys. For the readers of a plan nothing
-- changes: for any earlier decisions, routes, fuel and guards the answers, their order, their
-- repetitions, the prices and the status are those that the conditions before gave. More
-- generally, any conditions that hold of the consistent rows can be told in their place.
module CA28A.Exact where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime using (Decisions ; Status ; Outcome ; answers ; status ; join)
open import CA14C.Program using (Keys ; Bits ; Guards ; satisfies ; rows ; map)
open import CA15A.Solve using (by-store ; in-order)
open import CA18D.Order using (select-cong)
open import CA18D.Word using (consistent ; need)
open import CA19B.Plan
open import CA19B.Told using (told ; told-right ; satisfies-++ ; solved ; paid)
open import CA23G.Cursor using (firsts)
open import CA23G.Reader using (read ; ends)
open import CA23G.Right using (read-store ; gives-store ; charges-right)
import CA26E.Pairs as Before

private variable
  A : Set

------------------------------------------------------------------------
-- 1. Any conditions with the right meaning give the same rows in the same order.

same-solutions : (n : Nat) (δ : Decisions) (ks : Keys n) (cs gs : Guards n) → ((ρ : Bits n) → satisfies n cs ρ ≡ consistent n δ ks ρ)
               → by-store n (cs ++ gs) ≡ solved n δ ks gs
same-solutions n δ ks cs gs right = trans (in-order n (cs ++ gs)) (trans (select-cong tests (rows n)) (sym (in-order n (told n δ ks ++ gs))))
  where
  tests : (ρ : Bits n) → satisfies n (cs ++ gs) ρ ≡ satisfies n (told n δ ks ++ gs) ρ
  tests ρ = trans (satisfies-++ n cs gs ρ) (trans (cong (_&& satisfies n gs ρ) (trans (right ρ) (sym (told-right n δ ks ρ)))) (sym (satisfies-++ n (told n δ ks) gs ρ)))

as-before : (n : Nat) (δ : Decisions) (ks : Keys n) (gs : Guards n) → Before.solved-by-pairs n δ ks gs ≡ solved n δ ks gs
as-before n δ ks gs = same-solutions n δ ks (Before.told n δ ks) gs (Before.told-right n δ ks)

------------------------------------------------------------------------
-- 2. A plan with the conditions before: CA19B's account of it, with that one change

entered-before : Entry → Nat → (n : Nat) → Keys n → Guards n → (Bits n → A) → Outcome A
entered-before nothing        f n ks gs g = none
entered-before (just (t , δ)) f n ks gs g = paid (t + need n δ ks) f (map g (Before.solved-by-pairs n δ ks gs))

all-before : Nat → Decisions → List (Branch A) → Outcome A
all-before f δ []       = none
all-before f δ (β ∷ βs) = join (entered-before (enter δ (route β)) f (width β) (keys β) (guards β) (result β)) (all-before f δ βs)

before : Nat → Decisions → Plan A → Outcome A
before f δ p = all-before f δ (branches p)

private
  same-entry : (e : Entry) (f n : Nat) (ks : Keys n) (gs : Guards n) (g : Bits n → A) → entered-before e f n ks gs g ≡ entered e f n ks gs g
  same-entry nothing        f n ks gs g = refl
  same-entry (just (t , δ)) f n ks gs g = cong (λ ρs → paid (t + need n δ ks) f (map g ρs)) (as-before n δ ks gs)

  same-all : (f : Nat) (δ : Decisions) (βs : List (Branch A)) → all-before f δ βs ≡ all-observed f δ βs
  same-all f δ []       = refl
  same-all f δ (β ∷ βs) = trans (cong (λ o → join o (all-before f δ βs)) (same-entry (enter δ (route β)) f (width β) (keys β) (guards β) (result β)))
    (cong (join (observed f δ β)) (same-all f δ βs))

same-outcome : (f : Nat) (δ : Decisions) (p : Plan A) → before f δ p ≡ from-store f δ p
same-outcome f δ p = same-all f δ (branches p)

------------------------------------------------------------------------
-- 3. The ordered reader, for any number q of answers, and its status

same-reading : (f : Nat) (δ : Decisions) (p : Plan A) (q : Nat) → read f δ p q ≡ firsts q (answers (before f δ p))
same-reading f δ p q = trans (read-store f δ p q) (cong (λ o → firsts q (answers o)) (sym (same-outcome f δ p)))

same-status : (f : Nat) (δ : Decisions) (p : Plan A) → ends f δ p ≡ status (before f δ p)
same-status f δ p = trans (charges-right f δ (branches p)) (cong status (sym (same-outcome f δ p)))
