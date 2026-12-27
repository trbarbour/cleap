{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25R, the part that runs, first half: where the rows of a page go when the search gets
-- `g` more units of fuel, with the keys counted once. CA24Q's pass counts the open keys again
-- at each paid split, and for each open key of each row below a halted draw. Here the sizes of
-- the blocks are CA23H's list of powers of two, and each paid draw and each open key takes one
-- of them. No proof is here.
module CA25R.Rank where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice ; decided)
open import CA14C.Program using (Keys ; Bits ; map)
open import CA18D.Word using (need)
open import CA20C.Ends using (won ; lost)
open import CA20C.Assign using (assigned ; fateC)
open import CA23H.Page using (rows ; halves)
open import CA24Q.Refine using (Moved ; ended ; numbered ; side-false ; side-true)

private variable
  A : Set

------------------------------------------------------------------------
-- 1. The number of a row: among the rows of one path, and down the tree by its own bits

row-number  : (m : Nat) → Decisions → Keys m → List Nat → Bits m → Nat
row-numberC : Maybe Bool → (m : Nat) → Decisions → ID → Keys m → List Nat → Bool → Bits m → Nat
row-number zero    δ _        ss _       = 0
row-number (suc m) δ (i , is) ss (b , ρ) = row-numberC (decided i δ) m δ i is ss b ρ
row-numberC (just _) m δ i is ss       b     ρ = row-number m δ is ss ρ
row-numberC nothing  m δ i is []       b     ρ = 0
row-numberC nothing  m δ i is (s ∷ ss) false ρ = row-number m ((i , false) ∷ δ) is ss ρ
row-numberC nothing  m δ i is (s ∷ ss) true  ρ = s + row-number m ((i , true) ∷ δ) is ss ρ

rank    : (α : ID → Bool) (m : Nat) → Keys m → Nat → Decisions → Tree A → List Nat → Bits m → Nat
rankC   : (α : ID → Bool) → Maybe Bool → (m : Nat) → Keys m → Nat → Decisions → ID → Tree A → Tree A → List Nat → Bits m → Nat
rank-in : (α : ID → Bool) → Bool → (m : Nat) → Keys m → Nat → Decisions → ID → Tree A → Tree A → Nat → List Nat → Bits m → Nat
rank α m ws f δ (ret _)        ss ρ = row-number m δ ws ss ρ
rank α m ws f δ fail           ss ρ = row-number m δ ws ss ρ
rank α m ws f δ (choice i l r) ss ρ = rankC α (decided i δ) m ws f δ i l r ss ρ
rankC α (just false) m ws f       δ i l r ss       ρ = rank α m ws f δ l ss ρ
rankC α (just true)  m ws f       δ i l r ss       ρ = rank α m ws f δ r ss ρ
rankC α nothing      m ws zero    δ i l r ss       ρ = row-number m δ ws ss ρ
rankC α nothing      m ws (suc f) δ i l r []       ρ = 0
rankC α nothing      m ws (suc f) δ i l r (s ∷ ss) ρ = rank-in α (α i) m ws f δ i l r s ss ρ
rank-in α false m ws f δ i l r s ss ρ = rank α m ws f ((i , false) ∷ δ) l ss ρ
rank-in α true  m ws f δ i l r s ss ρ = s + rank α m ws f ((i , true) ∷ δ) r ss ρ

------------------------------------------------------------------------
-- 2. The page, end by end, as in CA24Q

go-on : (m : Nat) → Keys m → Nat → Decisions → ID → Tree A → Tree A → List Nat → Bits m → Moved m A
go-on m ws g δ i l r ss ρ = rankC (assigned m ws δ ρ) nothing m ws g δ i l r ss ρ , ρ , fateC (assigned m ws δ ρ) nothing g δ i l r

goes    : (len m : Nat) → Keys m → (f g : Nat) → Decisions → Tree A → List Nat → (off : Nat) → List (Moved m A)
goesC   : Maybe Bool → (len m : Nat) → Keys m → (f g : Nat) → Decisions → ID → Tree A → Tree A → List Nat → (off : Nat) → List (Moved m A)
goes-in : Bool → (len m : Nat) → Keys m → (f g : Nat) → Decisions → ID → Tree A → Tree A → Nat → List Nat → (off : Nat) → List (Moved m A)
goes zero      m ws f g δ t              ss off = []
goes (suc len) m ws f g δ (ret v)        ss off = map (ended (won v)) (numbered off (rows (suc len) m δ ws ss off))
goes (suc len) m ws f g δ fail           ss off = map (ended lost) (numbered off (rows (suc len) m δ ws ss off))
goes (suc len) m ws f g δ (choice i l r) ss off = goesC (decided i δ) (suc len) m ws f g δ i l r ss off
goesC (just false) len m ws f       g δ i l r ss       off = goes len m ws f g δ l ss off
goesC (just true)  len m ws f       g δ i l r ss       off = goes len m ws f g δ r ss off
goesC nothing      len m ws zero    g δ i l r ss       off = map (go-on m ws g δ i l r ss) (rows len m δ ws ss off)
goesC nothing      len m ws (suc f) g δ i l r []       off = []
goesC nothing      len m ws (suc f) g δ i l r (s ∷ ss) off = goes-in (off < s) len m ws f g δ i l r s ss off
goes-in true  len m ws f g δ i l r s ss off = map (side-false i s) (goes len m ws f g ((i , false) ∷ δ) l ss off)
                                           ++ map (side-true i s) (goes (len - (s - off)) m ws f g ((i , true) ∷ δ) r ss 0)
goes-in false len m ws f g δ i l r s ss off = map (side-true i s) (goes len m ws f g ((i , true) ∷ δ) r ss (off - s))

-- What a caller has: the rows of the page, each with its new position, route and end
gone : (m : Nat) → Keys m → (f g : Nat) → Decisions → Tree A → (off len : Nat) → List (Moved m A)
gone m ws f g δ t off len = goes len m ws f g δ t (halves (need m δ ws)) off

new-positions : (m : Nat) → Keys m → (f g : Nat) → Decisions → Tree A → (off len : Nat) → List Nat
new-positions m ws f g δ t off len = map fst (gone m ws f g δ t off len)
