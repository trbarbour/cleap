{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19D, closed cases with results written by hand, and the wrong ways.
module CA19D.Controls where

open import Kics.Base
open import Kics.Bag using (each)
open import CA13H.Language using (Val; Var; Problem; Atom; _is_; _≐_; _≢_)
open import CA13H.Store using (start)
open import CA15B.Program using (leaf; read; Partial; none)
open import CA15D.Rows using (map)
open import CA15D.Answer using (Answer; answer; private′; sure)
open import CA15D.Exact using (rest)
open import CA15D.Listed using (readout; readout?)
open import CA18C.Spec using (Shown)
open import CA18C.Regions using (itself; restrict)
open import CA18C.Exact using (top-part)
open import CA18C.Controls using (fresh)
open import CA19D.Spec
open import CA19D.Hide
open import CA19D.Commute using (told)
open import CA19D.Counts using (left-open)
open import CA19D.Whole
open import CA19D.Apart

pattern — = nothing
pattern F = just false
pattern T = just true

------------------------------------------------------------------------
-- Two common bits: which alternative, and x, which nobody reads. The caller sees x. So an
-- alternative speaks of three bits, the seen one first, and its own bits come before them.

seen : Var 3
seen = inl tt

⟪_,_⟫ : Maybe Bool → Maybe Bool → Partial 2
⟪ l , p ⟫ = l , p , tt

shows-x : Shown 2 1
shows-x = tt , (false , just (inr (inl tt)))

two : Branch 3 → Branch 3 → Search 2 1
two b₁ b₂ = read (inl tt) (leaf (shows-x , b₁)) (leaf (shows-x , b₂))

x-is : Bool → Problem 1
x-is b = inl tt is b ∷ []

-- The local bits, by their names inside the alternative
only₁ : Var (1 + 3)
only₁ = inl tt

first₂ second₂ : Var (2 + 3)
first₂  = inr (inl tt)
second₂ = inl tt

start-account : Search 2 1 → List (Open 2 1)
start-account = account 2 1 1 (none 2)

size : {A : Set} → List A → Nat
size []       = 0
size (_ ∷ xs) = suc (size xs)

derivations : {X : Set} → List (Entry 2 1 X) → Nat
derivations []                  = 0
derivations (answered _ _ ∷ es) = suc (derivations es)
derivations (_ ∷ es)            = derivations es

seen-rows : List (Partial 2 × Val 3) → List (Val 1)
seen-rows = map (λ e → top-part 2 1 (snd e))

-- For one account: derivations, completions, rows when hidden, rows when the unknowns are
-- removed, and different rows that the caller sees.
record Counted : Set where
  constructor counted
  field successes completed rows-hidden rows-removed different : Nat

tally : List (Open 2 1) → Counted
tally es = counted (derivations es) (size (each es (tagged-rows 2 1))) (size (each (map hidden es) (closed-rows 2 1)))
  (size (each (map removed es) (closed-rows 2 1))) (size (fresh 1 [] (seen-rows (each (map hidden es) (closed-rows 2 1)))))

------------------------------------------------------------------------
-- 1. No local bit in one alternative, and two in the other, which says nothing of them.

free₀ : Branch 3
free₀ = branch 0 []

free₂ : Branch 3
free₂ = branch 2 []

zero-two : Search 2 1
zero-two = two free₀ free₂

-- x has two values. The second alternative has four completions for each one.
zero-two-counts : (tally (start-account zero-two) ≡ counted 2 10 10 4 2)
                × (tally (map (narrow 2 1 (x-is true)) (start-account zero-two)) ≡ counted 2 5 5 2 1)
zero-two-counts = refl , refl

-- The five completions with x true. The type of each row has the number of its local bits.
pattern v₃ a b c   = ((tt , a) , b) , c
pattern v₅ a b c d e = ((((tt , a) , b) , c) , d) , e

five : delivered 2 1 1 (x-is true) zero-two
     ≡ (⟪ F , — ⟫ , (0 , v₃ false true true))
     ∷ (⟪ T , — ⟫ , (2 , v₅ true true true false false)) ∷ (⟪ T , — ⟫ , (2 , v₅ true true true false true))
     ∷ (⟪ T , — ⟫ , (2 , v₅ true true true true false))  ∷ (⟪ T , — ⟫ , (2 , v₅ true true true true true)) ∷ []
five = refl

five-filtered : filtered 2 1 (x-is true) (expanded 2 1 1 zero-two) ≡ delivered 2 1 1 (x-is true) zero-two
five-filtered = refl

-- Hidden first and then narrowed: the same entries.
either-order : (map hidden (map (narrow 2 1 (x-is true)) (start-account zero-two)) ≡ map (narrow-closed 2 1 (x-is true)) (map hidden (start-account zero-two)))
             × (map removed (map (narrow 2 1 (x-is true)) (start-account zero-two)) ≡ map (narrow-closed 2 1 (x-is true)) (map removed (start-account zero-two)))
either-order = refl , refl

------------------------------------------------------------------------
-- 2. A local bit that is constrained by the visible one

-- Alone it takes the value of x and has one completion for each row. Beside a second one
-- that is free there are two. One that must also be true tells that x is true.
follows₁ follows₂ forces₁ : Branch 3
follows₁ = branch 1 (only₁ ≐ skip 1 seen ∷ [])
follows₂ = branch 2 (first₂ ≐ skip 2 seen ∷ [])
forces₁  = branch 1 (only₁ ≐ skip 1 seen ∷ only₁ is true ∷ [])

factors : (left-open free₀ ≡ 0) × (left-open free₂ ≡ 2) × (left-open follows₁ ≡ 0) × (left-open follows₂ ≡ 1) × (left-open forces₁ ≡ 0)
factors = refl , refl , refl , refl , refl

follows-counts : (tally (start-account (two follows₁ follows₂)) ≡ counted 2 6 6 4 2) × (tally (start-account (two forces₁ free₀)) ≡ counted 2 3 3 3 2)
follows-counts = refl , refl

-- An answer with three open bits, all seen
open₃ : Answer 3
open₃ = answer 3 (start 3) (itself 3)

certainly : Atom 3 → Maybe (Answer 3) → Bool
certainly c nothing  = false
certainly c (just a) = sure c a

-- What was said through the hidden bit is still known without it, and no unknown is left.
still-known : (certainly (seen is true) (told forces₁ open₃) ≡ true) × (certainly (seen is true) (just open₃) ≡ false)
            × (map? private′ (told forces₁ open₃) ≡ just 3) × (map? private′ (extended forces₁ open₃) ≡ just 4)
still-known = refl , refl , refl , refl

------------------------------------------------------------------------
-- 3. An alternative that contradicts itself keeps its tag, and its sibling isn't touched.
-- One that only contradicts the condition does so at the same place in both orders.

no-way : Branch 3
no-way = branch 1 (only₁ ≐ skip 1 seen ∷ only₁ ≢ skip 1 seen ∷ [])

tags : List (Closed 2 1) → List (Partial 2 × Bool)
tags []                     = []
tags (answered σ _ ∷ es)    = (σ , true) ∷ tags es
tags (contradicted σ ∷ es)  = (σ , false) ∷ tags es
tags (failed σ ∷ es)        = tags es
tags (stopped σ u cs ∷ es)  = tags es

contradictory : (tags (map hidden (start-account (two no-way free₂))) ≡ (⟪ F , — ⟫ , false) ∷ (⟪ T , — ⟫ , true) ∷ [])
              × (tally (start-account (two no-way free₂)) ≡ counted 1 8 8 2 2)
              × (tags (map hidden (start-account (two forces₁ free₂))) ≡ (⟪ F , — ⟫ , true) ∷ (⟪ T , — ⟫ , true) ∷ [])
              × (tags (map hidden (map (narrow 2 1 (x-is false)) (start-account (two forces₁ free₂)))) ≡ (⟪ F , — ⟫ , false) ∷ (⟪ T , — ⟫ , true) ∷ [])
              × (tags (map (narrow-closed 2 1 (x-is false)) (map removed (start-account (two forces₁ free₂)))) ≡ (⟪ F , — ⟫ , false) ∷ (⟪ T , — ⟫ , true) ∷ [])
contradictory = refl , refl , refl , refl , refl

-- A stopped search owes the condition, and its alternative isn't there yet.
stopped-early : map hidden (map (narrow 2 1 (x-is true)) (account 2 1 0 (none 2) zero-two)) ≡ stopped (none 2) zero-two (x-is true) ∷ []
stopped-early = refl

------------------------------------------------------------------------
-- 4. A condition that mentions a hidden bit

-- Its variable has no counterpart outside, and those of the visible bits have one.
hidden-name : (lowered 2 {3} first₂ ≡ nothing) × (lowered 2 {3} second₂ ≡ nothing) × (lowered 2 {3} (skip 2 seen) ≡ just seen)
hidden-name = refl , refl , refl

-- Nor could it have a meaning. These two completions look the same outside, and the
-- condition holds for one of them.
no-meaning : (rest 1 3 (((v₃ false false false)) , false) ≡ rest 1 3 ((v₃ false false false) , true))
           × (size (readout? (restrict (only₁ is true ∷ []) (answer 4 (start 4) (itself 4)))) ≡ 8) × (size (readout (answer 4 (start 4) (itself 4))) ≡ 16)
no-meaning = refl , refl , refl

-- Wrong: using a visible name inside without moving it past the local bits. There the
-- newest name is a local bit, so the condition misses x, and half of the completions of
-- both values of x are left.
unmoved : (map (rest 1 3) (readout? (restrict (inl tt is true ∷ []) (answer 4 (start 4) (itself 4)))) ≡ readout open₃)
        × (size (map (rest 1 3) (readout? (restrict (lifted 1 (seen is true ∷ [])) (answer 4 (start 4) (itself 4))))) ≡ 8)
        × (certainly (seen is true) (map? (hide 1) (restrict (inl tt is true ∷ []) (answer 4 (start 4) (itself 4)))) ≡ false)
        × (certainly (seen is true) (map? (hide 1) (restrict (lifted 1 (seen is true ∷ [])) (answer 4 (start 4) (itself 4)))) ≡ true)
unmoved = refl , refl , refl , refl

------------------------------------------------------------------------
-- 5. Wrong: one name for the local bits of both alternatives

-- Each alternative relates its bit to x, in opposite ways. Both fit every x, each one with
-- its own bit. The mutant gives the second one's bit the name of the first one's.
opposes₁ : Branch 3
opposes₁ = branch 1 (only₁ ≢ skip 1 seen ∷ [])

aliased : Var (1 + 3) → Var (1 + (1 + 3))
aliased (inl _) = inr (inl tt)
aliased (inr x) = inr (inr x)

-- Alone each alternative is the same under both renamings. The client that asks for both
-- at once gets eight rows with the right one, and with the mutant none.
both-at-once : (size (readout? (map? (both-hidden 1 1) (joint follows₁ opposes₁ open₃))) ≡ 8)
             × (map? (both-hidden 1 1) (beside-by follows₁ opposes₁ aliased open₃) ≡ nothing)
both-at-once = refl , refl

apart-is-right : (apart 1 1 {3} only₁ ≡ inl tt) × (aliased only₁ ≡ inr (inl tt)) × (apart 1 1 {3} (skip 1 seen) ≡ aliased (skip 1 seen))
apart-is-right = refl , refl , refl

-- If both alternatives say the same, existence doesn't show the mistake. The number of
-- pairs does. The mutant's second condition only repeats the first one, so the bit that it
-- should have constrained is free, and there are twice as many pairs.
same-rows-more-pairs : (fresh 3 [] (readout? (map? (both-hidden 1 1) (beside-by follows₁ follows₁ aliased open₃))) ≡ readout? (map? (both-hidden 1 1) (joint follows₁ follows₁ open₃)))
                     × (size (readout? (joint follows₁ follows₁ open₃)) ≡ 8) × (size (readout? (beside-by follows₁ follows₁ aliased open₃)) ≡ 16)
same-rows-more-pairs = refl , refl , refl

------------------------------------------------------------------------
-- 6. Wrong: forgetting the tags. After hiding, the rows of the two alternatives with x
-- true differ only by the bit that is the tag. What the caller sees can't tell whether two
-- equal rows are two derivations or two completions of one.

seen-of : Search 2 1 → List (Val 1)
seen-of t = seen-rows (each (map hidden (map (narrow 2 1 (x-is true)) (start-account t))) (closed-rows 2 1))

one-or-two : (seen-of (two free₀ free₀) ≡ (tt , true) ∷ (tt , true) ∷ []) × (seen-of (two no-way (branch 1 [])) ≡ (tt , true) ∷ (tt , true) ∷ [])
           × (derivations (map (narrow 2 1 (x-is true)) (start-account (two free₀ free₀))) ≡ 2)
           × (derivations (map (narrow 2 1 (x-is true)) (start-account (two no-way (branch 1 [])))) ≡ 1)
one-or-two = refl , refl , refl , refl
