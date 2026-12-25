{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13G, part 8. The controls. All expected answers, their order, their labels and
-- the ways at the source are written by hand.
module CA13G.Cases where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Types
open import Meaning.Demand using (⊥ᵖ; zeroᵖ; sucᵖ)
open import CA9C.Cases using (reports)
open import CA13G.Source
open import CA13G.Same using (_⊢_≋_)
open import CA13G.Observe
open import CA13G.Correspond
open import CA13G.Twice
open import CA13G.Eager
open import CA13G.Boundary

------------------------------------------------------------------------
-- The lists

0ˢ 1ˢ 2ˢ coin : Num
0ˢ   = zeroˢ
1ˢ   = sucˢ 0ˢ
2ˢ   = sucˢ 1ˢ
coin = 0ˢ ⁇ⁿ 1ˢ

only : Num → Lst
only h = consˢ h nilˢ

failedTail failedHead failedBoth openHead openCell openTail everywhere : Lst
failedTail = consˢ 1ˢ failˡ
failedHead = consˢ failⁿ (only 2ˢ)
failedBoth = consˢ failⁿ failˡ
openHead   = only coin
openCell   = only 0ˢ ⁇ˡ only 1ˢ
openTail   = consˢ 0ˢ (nilˢ ⁇ˡ only 1ˢ)
everywhere = consˢ coin (nilˢ ⁇ˡ failˡ) ⁇ˡ nilˢ

-- All answers of an observation, in the order of the search, with fuel for all of it.
all-of-it : {R : Set} → Observation R → Lst → Outcome R
all-of-it O e = search (height (look O (listᴸ [] e))) [] (look O (listᴸ [] e))

finds : {R : Set} → List R → Outcome R
finds rs = outcome rs exhausted

-- Prefixes, written shortly.
stop : {A : Set} → Maybe (Nat × A)
stop = nothing
infixr 6 _and_
_and_ : {A : Set} → Nat → A → Maybe (Nat × A)
x and r = just (x , r)

------------------------------------------------------------------------
-- 1. Five lists that differ in how far they can be read

module Constructor where
  _ : all-of-it constructor-of nilˢ ≡ finds (empty ∷ [])
  _ = refl
  _ : all-of-it constructor-of failˡ ≡ finds []
  _ = refl
  _ : all-of-it constructor-of failedTail ≡ finds (cell ∷ [])
  _ = refl
  _ : all-of-it constructor-of failedHead ≡ finds (cell ∷ [])
  _ = refl
  _ : all-of-it constructor-of failedBoth ≡ finds (cell ∷ [])
  _ = refl
  -- The choice of the head isn't met, and that of the spine counts.
  _ : all-of-it constructor-of openHead ≡ finds (cell ∷ [])
  _ = refl
  _ : all-of-it constructor-of openCell ≡ finds (cell ∷ cell ∷ [])
  _ = refl
  _ : all-of-it constructor-of everywhere ≡ finds (cell ∷ empty ∷ [])
  _ = refl

module First where
  _ : all-of-it first-of nilˢ ≡ finds (nothing ∷ [])
  _ = refl
  _ : all-of-it first-of failedTail ≡ finds (just 1 ∷ [])
  _ = refl
  _ : all-of-it first-of openCell ≡ finds (just 0 ∷ just 1 ∷ [])
  _ = refl
  _ : all-of-it first-of openTail ≡ finds (just 0 ∷ [])
  _ = refl
  _ : all-of-it first-of everywhere ≡ finds (just 0 ∷ just 1 ∷ nothing ∷ [])
  _ = refl

  -- A failed spine and a cell whose head fails: this observation can't tell them
  -- apart, and the constructor can.
  _ : all-of-it first-of failˡ ≡ finds []
  _ = refl
  not-told-apart : all-of-it first-of failedBoth ≡ all-of-it first-of failˡ
  not-told-apart = refl
  told-apart : all-of-it constructor-of failedBoth ≡ all-of-it constructor-of failˡ → ⊥
  told-apart e = subst (λ { (outcome [] _) → ⊥ ; (outcome (_ ∷ _) _) → ⊤ }) e tt

module Prefix where
  -- Nothing is asked, so nothing can fail.
  _ : all-of-it (prefix-of 0) failˡ ≡ finds (tt ∷ [])
  _ = refl
  _ : all-of-it (prefix-of 1) failedTail ≡ finds (1 and tt ∷ [])
  _ = refl
  _ : all-of-it (prefix-of 2) failedTail ≡ finds []
  _ = refl
  _ : all-of-it (prefix-of 1) openTail ≡ finds (0 and tt ∷ [])
  _ = refl
  _ : all-of-it (prefix-of 2) openTail ≡ finds (0 and stop ∷ 0 and 1 and tt ∷ [])
  _ = refl
  _ : all-of-it (prefix-of 2) everywhere ≡ finds (0 and stop ∷ 1 and stop ∷ stop ∷ [])
  _ = refl

------------------------------------------------------------------------
-- 2. The same at the source: how many ways, as a type with that many elements

private
  one-way : (failedBoth ⇓ˡ constructorᵖ cell) ≡ (⊤ × ⊤)
  one-way = refl
  no-way : (failˡ ⇓ˡ constructorᵖ cell) ≡ ⊥
  no-way = refl
  no-first : (failedBoth ⇓ˡ firstᵖ (just 0)) ≡ (⊥ × ⊤)
  no-first = refl
  two-ways : (openCell ⇓ˡ constructorᵖ cell) ≡ ((⊤ × ⊤) ⊎ (⊤ × ⊤))
  two-ways = refl
  hidden-choice : (openHead ⇓ˡ constructorᵖ cell) ≡ (⊤ × ⊤)
  hidden-choice = refl

-- The two are equal answers and different derivations, which is how they count.
twice-cell : Derivation [] (Program.program constructor-of openCell) cell ≅ (⊤ × ⊤) ⊎ (⊤ × ⊤)
twice-cell = Program.ways≅ constructor-of openCell cell

------------------------------------------------------------------------
-- 3. Labels. The latest decision comes first. The spine's choice has the identity [],
-- the head of its first alternative is at `left (left [])`.

labels-everywhere : reports (Program.program first-of everywhere) ≡
  (just 0 , (left (left []) , false) ∷ ([] , false) ∷ []) ∷ (just 1 , (left (left []) , true) ∷ ([] , false) ∷ []) ∷ (nothing , ([] , true) ∷ []) ∷ []
labels-everywhere = refl

-- And as the source derivation has them, by `marksˡ`.
labels-source : marksˡ [] everywhere (firstᵖ (just 1)) (inl (inr tt , tt)) [] ≡ (left (left []) , true) ∷ ([] , false) ∷ []
labels-source = refl

------------------------------------------------------------------------
-- 4. A cut. The three observations need different fuel of one list.

module Cut where
  at : {R : Set} → Nat → Observation R → Lst → Outcome R
  at f O e = search f [] (look O (listᴸ [] e))

  _ : at 0 constructor-of openHead ≡ outcome (cell ∷ []) exhausted
  _ = refl
  _ : at 0 first-of openHead ≡ outcome [] cut
  _ = refl
  _ : at 1 first-of openHead ≡ outcome (just 0 ∷ just 1 ∷ []) exhausted
  _ = refl
  -- What costs one is there, what costs two is not.
  _ : at 1 (prefix-of 2) everywhere ≡ outcome (stop ∷ []) cut
  _ = refl
  _ : costˡ everywhere (prefixᵖ 2 stop) (inr tt) ≡ 1
  _ = refl
  _ : costˡ everywhere (prefixᵖ 2 (0 and stop)) (inl (inl tt , inl tt)) ≡ 3
  _ = refl
  _ : at 2 (prefix-of 2) everywhere ≡ outcome (stop ∷ []) cut
  _ = refl
  _ : at 3 (prefix-of 2) everywhere ≡ outcome (0 and stop ∷ 1 and stop ∷ stop ∷ []) exhausted
  _ = refl
  -- A cut with every answer in it: the last open choice leads to failure alone.
  only-failure : Lst
  only-failure = nilˢ ⁇ˡ (failˡ ⁇ˡ failˡ)
  _ : at 1 constructor-of only-failure ≡ outcome (empty ∷ []) cut
  _ = refl
  _ : at 2 constructor-of only-failure ≡ outcome (empty ∷ []) exhausted
  _ = refl

------------------------------------------------------------------------
-- 5. A selected cell, observed twice

module Selected where
  all-pairs : {R R′ : Set} → Tree (R × R′) → Outcome (R × R′)
  all-pairs t = search (height t) [] t

  one-cell : all-pairs (shared first-of first-of openCell (just 0) (just 0)) ≡ finds ((just 0 , just 0) ∷ (just 1 , just 1) ∷ [])
  one-cell = refl
  two-cells : all-pairs (fresh first-of first-of openCell (just 0) (just 0)) ≡
    finds ((just 0 , just 0) ∷ (just 0 , just 1) ∷ (just 1 , just 0) ∷ (just 1 , just 1) ∷ [])
  two-cells = refl

  -- The parts of 0 and of 1 clash, so with one cell no way leads to both.
  clashes : firstᵖ (just 0) ⊔ˡ firstᵖ (just 1) ≡ nothing
  clashes = refl
  never-mixed : (t : Listᴸ) (δ : Decisions) → Derivation δ (One.together first-of first-of t (just 0) (just 1)) (just 0 , just 1) → ⊥
  never-mixed t = One.clash first-of first-of t (just 0) (just 1) clashes

  -- Equal answers: the cell's choice counts once for one cell, and for two cells twice.
  count-shared : all-pairs (shared constructor-of constructor-of openCell cell cell) ≡ finds ((cell , cell) ∷ (cell , cell) ∷ [])
  count-shared = refl
  count-fresh : all-pairs (fresh constructor-of constructor-of openCell cell cell) ≡
    finds ((cell , cell) ∷ (cell , cell) ∷ (cell , cell) ∷ (cell , cell) ∷ [])
  count-fresh = refl

  -- Two different observations of one cell: the join is what the longer one needs.
  joined-part : constructorᵖ cell ⊔ˡ firstᵖ (just 1) ≡ just (firstᵖ (just 1))
  joined-part = refl
  _ : (e : Lst) → Derivation [] (shared constructor-of first-of e cell (just 1)) (cell , just 1) ≅ (e ⇓ˡ firstᵖ (just 1))
  _ = λ e → shared≅ constructor-of first-of e cell (just 1) _ refl

-- Identities that repeat inside one list, which no source list here has: the head and
-- the tail turn on one choice. `meets` covers it, since it holds for every runtime list.
module Tied where
  tied : Listᴸ
  tied = consᴸ (choiceᴺ [] zeroᴸ (sucᴸ zeroᴸ)) (choiceᴸ [] nilᴸ (consᴸ (sucᴸ (sucᴸ zeroᴸ)) nilᴸ))
  _ : search 2 [] (prefixᴸ 2 tied) ≡ finds (0 and stop ∷ 1 and 2 and tt ∷ [])
  _ = refl
  no-other : Derivation [] (prefixᴸ 2 tied) (0 and 2 and tt) → ⊥
  no-other (inl d) = subst (λ { (just (_ , nothing)) → ⊤ ; _ → ⊥ }) d tt
  no-other (inr d) = subst (λ { (just (suc _ , _)) → ⊤ ; _ → ⊥ }) d tt

------------------------------------------------------------------------
-- 6. The eager traversal

module Eagerly where
  eagerly : {R : Set} → Observation R → Lst → Outcome R
  eagerly O e = search (height (eager O (listᴸ [] e))) [] (eager O (listᴸ [] e))

  -- It loses an answer where the tail, or the head, fails behind the constructor.
  lost-tail : eagerly constructor-of failedTail ≡ finds []
  lost-tail = refl
  lost-head : eagerly constructor-of failedHead ≡ finds []
  lost-head = refl
  -- It repeats one where it makes a choice that nobody asked for.
  repeated : eagerly constructor-of openHead ≡ finds (cell ∷ cell ∷ [])
  repeated = refl
  -- And it is cut where the observation itself is finished.
  cut-early : search 0 [] (eager constructor-of (listᴸ [] openHead)) ≡ outcome [] cut
  cut-early = refl

  not-eager : ((t : Listᴸ) → Derivation [] (constructorᴸ t) cell → Derivation [] (eager constructor-of t) cell) → ⊥
  not-eager f = f (listᴸ [] failedTail) refl

  -- A context in which it agrees: a bound that is longer than the list.
  agrees-here : eagerly (prefix-of 3) openTail ≡ all-of-it (prefix-of 3) openTail
  agrees-here = refl
  agrees-shown : all-of-it (prefix-of 3) openTail ≡ finds (0 and stop ∷ 0 and 1 and stop ∷ [])
  agrees-shown = refl
  agrees-because : (δ : Decisions) → δ ⊢ (eager (prefix-of 3) (listᴸ [] openTail) , 0 and 1 and stop) ≋ (prefixᴸ 3 (listᴸ [] openTail) , 0 and 1 and stop)
  agrees-because = prefix-agrees 3 (listᴸ [] openTail) (0 and 1 and stop) tt
  -- With the bound of one element it doesn't: nobody asks how the list goes on.
  asked-too-much : eagerly (prefix-of 1) openTail ≡ finds (0 and tt ∷ 0 and tt ∷ [])
  asked-too-much = refl

------------------------------------------------------------------------
-- 7. One answer with two parts

module TwoParts where
  zeros : Lst
  zeros = consˢ 0ˢ failˡ ⁇ˡ consˢ 1ˢ (consˢ 0ˢ failˡ)

  _ : search 1 [] (zeroAmong 2 (listᴸ [] zeros)) ≡ finds (true ∷ true ∷ [])
  _ = refl
  _ : all-of-it (route-of 2) zeros ≡ finds (found ∷ past 0 found ∷ [])
  _ = refl
  parts : (routeᵖ 2 found ≡ consᵖ zeroᵖ hole) × (routeᵖ 2 (past 0 found) ≡ consᵖ (sucᵖ zeroᵖ) (consᵖ zeroᵖ hole))
  parts = refl , refl
