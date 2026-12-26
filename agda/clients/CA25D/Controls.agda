{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25D, closed cases with numbers written by hand, and wrong ways to count refuted.
module CA25D.Controls where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_)
open import Kics.Runtime using (Decisions ; ID ; exhausted ; cut)
open import CA15A.Solve using (store)
open import CA14C.Program using (Keys ; Bits ; Guards ; Term ; Var ; var ; bit ; _≐_ ; _≠_ ; map)
open import CA18D.Word using (need)
open import CA19B.Plan using (Plan ; block ; split)
open import CA20C.Controls using (x ; y ; z ; xyz ; mixed)
open import CA20C.Partition using (Asks-only)
open import CA21E.Fates using (two^)
open import CA23F.Interval using (_to_ ; report ; per-row) renaming (interval to asking)
open import CA23F.Truth using (final)
open import CA25D.Direct
open import CA25D.Exact using (splits)

------------------------------------------------------------------------
-- 1. Three positions with three keys, and no earlier decision

a b c : Term 3
a = var (inl tt)
b = var (inr (inl tt))
c = var (inr (inr (inl tt)))

-- The free positions, the winners counted directly and by the table of assignments
direct : (m : Nat) → Keys m → Decisions → (n : Nat) → Keys n → Guards n → Maybe Nat × (Nat × Nat)
direct m ws δ n ks gs = classes n δ ks gs , winners m ws n δ ks gs , final m ws δ (block n ks gs λ _ → 1)

no-guard equal chain unequal : Guards 3
no-guard = []
equal    = a ≐ b ∷ []
chain    = a ≐ b ∷ b ≐ c ∷ []
unequal  = a ≠ b ∷ b ≠ c ∷ []

components : (direct 3 xyz [] 3 xyz no-guard ≡ (just 3 , 8 , 8)) × (direct 3 xyz [] 3 xyz equal ≡ (just 2 , 4 , 4))
           × (direct 3 xyz [] 3 xyz chain ≡ (just 1 , 2 , 2)) × (direct 3 xyz [] 3 xyz unequal ≡ (just 1 , 2 , 2))
components = refl , refl , refl , refl

-- Around a cycle of an odd number of disequalities no row passes. An even number is one component.
odd : Guards 3
odd = a ≠ b ∷ b ≠ c ∷ c ≠ a ∷ []

square : Keys 4
square = x , y , z , (true ∷ true ∷ []) , tt

even : Guards 4
even = var (inl tt) ≠ var (inr (inl tt)) ∷ var (inr (inl tt)) ≠ var (inr (inr (inl tt)))
     ∷ var (inr (inr (inl tt))) ≠ var (inr (inr (inr (inl tt)))) ∷ var (inr (inr (inr (inl tt)))) ≠ var (inl tt) ∷ []

cycles : (direct 3 xyz [] 3 xyz odd ≡ (nothing , 0 , 0)) × (direct 4 square [] 4 square even ≡ (just 1 , 2 , 2))
cycles = refl , refl

-- Fixed by the guards: one solution and no free position. That isn't a contradiction.
fixed : (direct 3 xyz [] 3 xyz (a ≐ bit true ∷ chain) ≡ (just 0 , 1 , 1)) × (direct 3 xyz [] 3 xyz (a ≐ bit true ∷ c ≐ bit false ∷ chain) ≡ (nothing , 0 , 0))
fixed = refl , refl

------------------------------------------------------------------------
-- 2. Repeated and decided keys

first second : Term 2
first  = var (inl tt)
second = var (inr (inl tt))

-- Two positions and one key: one component without any guard, and none with a disequality.
repeated : (direct 3 xyz [] 2 (x , x , tt) [] ≡ (just 1 , 8 , 8)) × (direct 3 xyz [] 2 (x , x , tt) (first ≐ second ∷ []) ≡ (just 1 , 8 , 8))
         × (direct 3 xyz [] 2 (x , x , tt) (first ≠ second ∷ []) ≡ (nothing , 0 , 0))
repeated = refl , refl , refl

-- A class that an earlier decision settles isn't free, also through an equality.
decided-key : (direct 3 xyz ((x , true) ∷ []) 2 (x , y , tt) [] ≡ (just 1 , 4 , 4))
            × (direct 3 xyz ((x , true) ∷ []) 2 (x , y , tt) (first ≐ second ∷ []) ≡ (just 0 , 2 , 2))
            × (direct 3 xyz ((x , true) ∷ []) 2 (x , y , tt) (first ≐ bit false ∷ []) ≡ (nothing , 0 , 0))
decided-key = refl , refl , refl

------------------------------------------------------------------------
-- 3. No position at all, and keys that only the caller asks for

nowhere : (direct 0 tt [] 0 tt [] ≡ (just 0 , 1 , 1)) × (direct 3 xyz [] 0 tt [] ≡ (just 0 , 8 , 8)) × (direct 3 xyz [] 0 tt (bit true ≐ bit false ∷ []) ≡ (nothing , 0 , 0))
nowhere = refl , refl , refl

-- z is requested and isn't drawn. Asked for twice, it counts once.
outside : (direct 2 (x , y , tt) [] 2 (x , y , tt) (first ≐ second ∷ []) ≡ (just 1 , 2 , 2)) × (direct 3 xyz [] 2 (x , y , tt) (first ≐ second ∷ []) ≡ (just 1 , 4 , 4))
        × (direct 4 (x , z , y , z , tt) [] 2 (x , y , tt) (first ≐ second ∷ []) ≡ (just 1 , 4 , 4))
outside = refl , refl , refl

-- The request has to name the block's open keys. Without y it is wrong, and the theorem doesn't apply.
unnamed : (direct 1 (x , tt) [] 2 (x , y , tt) [] ≡ (just 2 , 4 , 2)) × (Asks-only 1 (x , tt) [] (block 2 (x , y , tt) [] λ _ → 1) → ⊥)
unnamed = refl , λ h → no (h (inr (inl tt)))
  where
  no : (Σ (Var 1) λ v → _) ⊎ (false ≡ true) → ⊥
  no (inl (inl _ , ()))
  no (inr ())

------------------------------------------------------------------------
-- 4. Against CA23F, and plans. The numbers don't end a search.

xy : Keys 2
xy = x , y , tt

same-bits : Plan Nat
same-bits = block 2 xy (first ≐ second ∷ []) λ _ → 1

against : (map (λ f → asking 3 xyz f [] same-bits) (0 ∷ 1 ∷ 2 ∷ []) ≡ (2 to 8) ∷ (2 to 8) ∷ (4 to 4) ∷ [])
        × (map (λ f → interval 3 xyz f [] same-bits) (0 ∷ 1 ∷ 2 ∷ []) ≡ (4 to 4) ∷ (4 to 4) ∷ (4 to 4) ∷ [])
against = refl , refl

still-cut : (reported 3 xyz 0 [] same-bits ≡ report (4 to 4) cut) × (reported 3 xyz 2 [] same-bits ≡ report (4 to 4) exhausted)
still-cut = refl , refl

-- A stopped split keeps 0 to all rows, also if both of its sides are easy to count.
choice : Plan Nat
choice = split z same-bits (block 2 xy [] λ _ → 1)

at-split : (map (λ f → interval 3 xyz f [] choice) (0 ∷ 1 ∷ []) ≡ (0 to 8) ∷ (6 to 6) ∷ []) × (final 3 xyz [] choice ≡ 6)
         × (splits choice ≡ 1) × (map (λ f → asking 3 xyz f [] choice) (1 ∷ 2 ∷ 3 ∷ []) ≡ (2 to 8) ∷ (2 to 8) ∷ (6 to 6) ∷ [])
at-split = refl , refl , refl , refl

mixture : (map (λ f → interval 3 xyz f [] mixed) (0 ∷ 1 ∷ 2 ∷ []) ≡ (0 to 8) ∷ (0 to 4) ∷ (3 to 3) ∷ []) × (final 3 xyz [] mixed ≡ 3)
        × (map (λ f → asking 3 xyz f [] mixed) (2 ∷ 3 ∷ []) ≡ (3 to 4) ∷ (3 to 3) ∷ [])
mixture = refl , refl , refl

------------------------------------------------------------------------
-- 5. A wide block. A list of its solutions would have 2^64 rows.

binary : Nat → ID
binary zero    = []
binary (suc n) = true ∷ binary n

keys : (n : Nat) → Keys n
keys zero    = tt
keys (suc n) = binary n , keys n

wide : (classes 64 [] (keys 64) [] ≡ just 64) × (winners 64 (keys 64) 64 [] (keys 64) [] ≡ 18446744073709551616)
wide = refl , refl

------------------------------------------------------------------------
-- 6. Wrong accounts

-- A contradiction taken for a store without free positions
confused : Maybe Nat → Nat
confused nothing  = two^ 0
confused (just k) = two^ k
not-confused : ((n : Nat) (δ : Decisions) (ks : Keys n) (gs : Guards n) → confused (classes n δ ks gs) ≡ solutions n δ ks gs) → ⊥
not-confused h with h 0 [] tt (bit true ≐ bit false ∷ [])
... | ()

-- The guards alone, without repeated keys and decisions
guards-only : (n : Nat) → Guards n → Nat
guards-only n gs = power (classes-in n (store n gs))
not-guards-only : ((n : Nat) (δ : Decisions) (ks : Keys n) (gs : Guards n) → guards-only n gs ≡ solutions n δ ks gs) → ⊥
not-guards-only h with h 2 [] (x , x , tt) []
... | ()

-- The keys outside the block taken as those that the request leaves open before the block
too-heavy : (m : Nat) (ws : Keys m) (n : Nat) → Decisions → Keys n → Guards n → Nat
too-heavy m ws n δ ks gs = solutions n δ ks gs * two^ (need m δ ws)
not-too-heavy : (too-heavy 1 (x , tt) 1 [] (x , tt) [] ≡ 4) × (winners 1 (x , tt) 1 [] (x , tt) [] ≡ 2) × (per-row 1 (x , tt) 1 [] (x , tt) ≡ 1)
not-too-heavy = refl , refl , refl
