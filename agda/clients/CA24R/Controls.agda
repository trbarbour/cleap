{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24R, closed cases with numbers written by hand: where one interval lies in the other,
-- the smallest cases where neither does, and what is asked of the solver.
module CA24R.Controls where

open import Kics.Base
open import Kics.Bag using (each)
open import Kics.Runtime using (Decisions ; _≤_)
open import CA14C.Program using (Keys ; Guards ; Term ; Atom ; bit ; var ; _≐_ ; _≠_ ; map)
open import CA14C.Project using (size)
open import CA19B.Plan using (Plan ; block ; split)
open import CA20C.Controls using (x ; y ; z ; xyz ; mixed)
open import CA23F.Controls using (xy ; first ; second ; always ; never ; both-equal ; both-true ; hidden ; wide ; keys)
open import CA23F.Interval using (Bounds ; _to_ ; least ; most)
open import CA23F.Sound using (Inside)
open import CA23F.Truth using (final)
open import CA24R.Both

-- For the request x, y and one fuel: by block, by prefix, and the final number
three : Nat → Decisions → Plan Nat → Bounds × Bounds × Nat
three f δ p = by-block 2 xy f δ p , by-prefix 2 xy f δ p , final 2 xy δ p

-- Starts and rows, by block and by prefix
works : Nat → Plan Nat → Work × Work
works f p = work-by-block f [] p , work-by-prefix f [] p

------------------------------------------------------------------------
-- 1. Neither lies in the other. The block wants x, and x is paid. The prefix with x false can't
-- win, so CA22I says at most two. CA23F says at least one. Two rows win.

wants-x : Plan Nat
wants-x = block 2 xy (first ≐ bit true ∷ []) λ _ → 1

crossed : three 1 [] wants-x ≡ (1 to 4 , 0 to 2 , 2)
crossed = refl

crossed-together : together 2 xy 1 [] wants-x ≡ 1 to 2
crossed-together = refl

block-not-inside : Inside (by-block 2 xy 1 [] wants-x) (by-prefix 2 xy 1 [] wants-x) → ⊥
block-not-inside (_ , ())

prefix-not-inside : Inside (by-prefix 2 xy 1 [] wants-x) (by-block 2 xy 1 [] wants-x) → ⊥
prefix-not-inside (() , _)

-- The same with one winner
one-winner : (three 1 [] both-true ≡ (1 to 4 , 0 to 2 , 1)) × (together 2 xy 1 [] both-true ≡ 1 to 2)
one-winner = refl , refl

------------------------------------------------------------------------
-- 2. Two winners, but one on each side of x: each prefix can win, and CA23F's lies inside.

two-winners : three 1 [] both-equal ≡ (1 to 4 , 0 to 4 , 2)
two-winners = refl

-- 3. Nothing paid: CA23F's lies inside. A block that can't win: they are equal. A finished one, too.

nothing-paid : (three 0 [] wants-x ≡ (1 to 4 , 0 to 4 , 2)) × (three 0 [] never ≡ (0 to 0 , 0 to 0 , 0)) × (three 1 [] never ≡ (0 to 0 , 0 to 0 , 0))
             × (three 2 [] wants-x ≡ (2 to 2 , 2 to 2 , 2))
nothing-paid = refl , refl , refl , refl

-- x decided before: the unit goes to y.
preset : (three 0 ((x , true) ∷ []) wants-x ≡ (1 to 2 , 0 to 2 , 2)) × (three 0 ((x , false) ∷ []) wants-x ≡ (0 to 0 , 0 to 0 , 0))
preset = refl , refl

------------------------------------------------------------------------
-- 4. Splits

-- At a stopped split nothing is asked, and they are equal.
split-stopped : (three 0 [] (split x wants-x never) ≡ (0 to 4 , 0 to 4 , 0)) × (works 0 (split x wants-x never) ≡ (0 starts 0 rows , 0 starts 0 rows))
split-stopped = refl , refl

mixed-both : map (λ f → by-block 3 xyz f [] mixed , by-prefix 3 xyz f [] mixed) (0 ∷ 1 ∷ 2 ∷ 3 ∷ []) ≡ (0 to 8 , 0 to 8) ∷ (0 to 4 , 0 to 4) ∷ (3 to 4 , 2 to 4) ∷ (3 to 3 , 3 to 3) ∷ []
mixed-both = refl

------------------------------------------------------------------------
-- 5. All blocks with two positions, both kinds of words and at most two guards, at 0, 1 and 2
-- units. How often is each interval inside the other?

private
  terms : List (Term 2)
  terms = bit false ∷ bit true ∷ first ∷ second ∷ []

  atoms : List (Atom 2)
  atoms = each terms λ s → each terms λ t → s ≐ t ∷ s ≠ t ∷ []

  guards : List (Guards 2)
  guards = [] ∷ map (_∷ []) atoms ++ each atoms λ g → map (λ h → g ∷ h ∷ []) atoms

  under : Nat → Nat → Bool
  under zero    _       = true
  under (suc a) zero    = false
  under (suc a) (suc b) = under a b

  inside : Bounds → Bounds → Bool
  inside b c = under (least c) (least b) && under (most b) (most c)

  record Tally : Set where
    constructor tally
    field
      are-equal block-inside prefix-inside neither : Nat

  count-one : Bool → Bool → Tally → Tally
  count-one true  true  (tally a b c d) = tally (suc a) b c d
  count-one true  false (tally a b c d) = tally a (suc b) c d
  count-one false true  (tally a b c d) = tally a b (suc c) d
  count-one false false (tally a b c d) = tally a b c (suc d)

  tallied : Nat → Keys 2 → Tally
  tallied f ks = go guards
    where
    go : List (Guards 2) → Tally
    go []         = tally 0 0 0 0
    go (gs ∷ gss) = let p = block 2 ks gs λ _ → 1 ; b = by-block 2 xy f [] p ; c = by-prefix 2 xy f [] p in count-one (inside b c) (inside c b) (go gss)

-- For x, y: nothing paid, one unit, all. Then for x, x. A block with one key never has neither.
census : (tallied 0 xy ≡ tally 426 631 0 0) × (tallied 1 xy ≡ tally 426 239 0 392) × (tallied 2 xy ≡ tally 1057 0 0 0)
       × (tallied 0 (x , x , tt) ≡ tally 584 473 0 0) × (tallied 1 (x , x , tt) ≡ tally 1057 0 0 0)
census = refl , refl , refl , refl , refl

------------------------------------------------------------------------
-- 6. What is asked. Six of eight units are paid: 64 prefixes.

asked-of-wide : works 6 wide ≡ (1 starts 1 rows , 64 starts 64 rows)
asked-of-wide = refl

asked-by-paid : map (λ f → works f wants-x) (0 ∷ 1 ∷ 2 ∷ []) ≡ (1 starts 1 rows , 1 starts 1 rows) ∷ (1 starts 1 rows , 2 starts 1 rows) ∷ (0 starts 0 rows , 0 starts 0 rows) ∷ []
asked-by-paid = refl

asked-never : works 1 never ≡ (1 starts 0 rows , 2 starts 0 rows)
asked-never = refl
