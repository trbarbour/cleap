{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22D, the weights. The sum over the waiting items is the number of assignments in the
-- flat table that halt in the search. The walk that adds it up looks at each item once.
module CA22D.Weight where

open import Kics.Base
open import Kics.Bag using (_≅_ ; iso ; to ; from ; from-to ; to-from ; id≅ ; _∘≅_ ; Σ≅ ; ×≅ ; each ; ∈-each ; sym ; trans ; cong)
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Paths using (select-in)
open import CA14C.Project using () renaming (size to size′)
open import CA15C.Finite using (Once ; size ; size-same)
open import CA18D.Word using (need ; length ; Consistent)
open import CA18D.Paths using (Consistent-unique ; fitting-once)
open import CA18H.Lists using (total ; size-each)
open import CA19B.Plan
open import CA19B.Table using (power ; unguarded ; how-many)
open import CA19B.Told using (solved)
open import CA20C.Assign using (fate ; assigned)
open import CA20C.Match using (halts)
open import CA20C.Order using (assignments)
open import CA20C.Partition using (Covers)
open import CA20D.Account
open import CA20D.Depth using (two-to ; nested ; held-items ; all-open)
open import CA22D.Stands
open import CA22D.Sets

private variable
  A B : Set

private
  inverse : A ≅ B → B ≅ A
  inverse f = iso (from f) (to f) (to-from f) (from-to f)

  listed : {xs ys : List A} {v : A} → xs ≡ ys → v ∈ xs ≅ v ∈ ys
  listed refl = id≅

  sizes : (xs : List A) → size xs ≡ size′ xs
  sizes []       = refl
  sizes (x ∷ xs) = cong suc (sizes xs)

  add : {a a′ b b′ : Nat} → a ≡ a′ → b ≡ b′ → a + b ≡ a′ + b′
  add refl refl = refl

------------------------------------------------------------------------
-- The walk

adds-up : (m : Nat) (ws : Keys m) (hs : List (Held A)) → sum (weigh m ws hs) ≡ total (weight m ws) hs
adds-up m ws []       = refl
adds-up m ws (h ∷ hs) = cong (weight m ws h +_) (adds-up m ws hs)

each-once-looked : (m : Nat) (ws : Keys m) (hs : List (Held A)) → visits (weigh m ws hs) ≡ length hs
each-once-looked m ws []       = refl
each-once-looked m ws (h ∷ hs) = cong suc (each-once-looked m ws hs)

------------------------------------------------------------------------
-- Against the flat table

-- All assignments, each followed for itself, and those that halt
halted-table : (m : Nat) → Keys m → Nat → Decisions → Plan A → List (Bits m)
halted-table m ws f δ p = select (λ ρ → halts (snd (fate (assigned m ws δ ρ) f δ (tree p)))) (assignments m ws δ)

module _ {A : Set} (m : Nat) (ws : Keys m) (δ : Decisions) (p : Plan A) (c : Covers m ws δ (tree p)) (f : Nat) where

  private
    table : List (Bits m)
    table = halted-table m ws f δ p

  -- The same assignments, item by item
  item-table : Held A → List (Bits m)
  item-table h = solved m (decisions h) ws []

  by-items : List (Bits m)
  by-items = each (waiting (account f δ [] p)) item-table

  private
    completion : (δ : Decisions) (ρ : Bits m) → ρ ∈ solved m δ ws [] ≅ Consistent m δ ws ρ
    completion δ ρ = listed (unguarded m δ ws) ∘≅ fitting-once m δ ws ρ

    in-table : (ρ : Bits m) → ρ ∈ table ≅ Stopped-row m ws δ p c f ρ
    in-table ρ = select-in _ (assignments m ws δ) ρ ∘≅ ×≅ (completion δ ρ) id≅

    in-items : (ρ : Bits m) → ρ ∈ by-items ≅ Waits-in m ws δ p c f ρ
    in-items ρ = ∈-each (waiting (account f δ [] p)) item-table ∘≅ Σ≅ λ h → ×≅ id≅ (completion (decisions h) ρ)

  -- One place in one list for each place in the other
  same-rows : (ρ : Bits m) → ρ ∈ table ≅ ρ ∈ by-items
  same-rows ρ = in-table ρ ∘≅ partition m ws δ p c f ρ ∘≅ inverse (in-items ρ)

  items-once : Once by-items
  items-once ρ s t = trans (sym (from-to F s)) (trans (cong (from F) (apart m ws δ p c f ρ (to F s) (to F t))) (from-to F t))
    where F = in-items ρ

  table-once : Once table
  table-once ρ s t = trans (sym (from-to F s)) (trans (cong (from F) (items-once ρ (to F s) (to F t))) (from-to F t))
    where F = same-rows ρ

  item-size : (h : Held A) → size (item-table h) ≡ weight m ws h
  item-size h = trans (sizes (item-table h)) (how-many m ws (decisions h) [])

  -- The main equation: no assignment is listed on the left.
  weights : sum (halting m ws f δ p) ≡ size (halted-table m ws f δ p)
  weights = trans (adds-up m ws hs) (trans (sym (totals hs)) (trans (sym (size-each hs item-table))
    (size-same by-items table items-once table-once (λ ρ → from (same-rows ρ)) (λ ρ → to (same-rows ρ)))))
    where
    hs = waiting (account f δ [] p)
    totals : (hs : List (Held A)) → total (λ h → size (item-table h)) hs ≡ total (weight m ws) hs
    totals []       = refl
    totals (h ∷ hs) = add (item-size h) (totals hs)

------------------------------------------------------------------------
-- Visits on CA20D's depth family: `f + suc k` keys, one below the other, and fuel `f`

visits-nested : (m : Nat) (ws : Keys m) (f k : Nat) (g : Bits (f + suc k) → A) → visits (halting m ws f [] (nested (f + suc k) g)) ≡ two-to f
visits-nested m ws f k g = trans (each-once-looked m ws _) (held-items f k g [] [] (all-open (f + suc k)))
