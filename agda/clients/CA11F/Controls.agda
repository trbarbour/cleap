{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11F, closed trees with results written by hand, and six machines that go
-- wrong at a pause or at a choice.
module CA11F.Controls where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA10E.Budgets using (index)
open import CA10E.Controls using (again)
open import CA11F.Machine
open import CA11F.Meaning
open import CA11F.Work
open import CA11F.Labelled
open import CA11F.Session

a b c : ID
a = []
b = left []
c = right []

at-root : {A : Set} → Nat → Tree A → State A
at-root n t = start n [] t

------------------------------------------------------------------------
-- No quota, and a pause between siblings

sevens : Tree Nat
sevens = choice a (ret 7) (ret 7)

-- Without a quota nothing happens. The empty list is no claim.
nothing-yet : resume 0 (at-root 1 sevens) ≡ at-root 1 sevens
nothing-yet = refl
nothing-said : (phase (at-root 1 sevens) ≡ paused) × (so-far (at-root 1 sevens) ≡ [])
nothing-said = refl , refl

-- After the left leaf, the right one is pending with its own path and fuel.
between : resume 2 (at-root 1 sevens) ≡ state (7 ∷ []) exhausted (item 0 ((a , true) ∷ []) (ret 7) ∷ [])
between = refl
then : (phase (resume 1 (resume 2 (at-root 1 sevens))) ≡ finished exhausted) × (reported (resume 1 (resume 2 (at-root 1 sevens))) ≡ search 1 [] sevens)
then = refl , refl

-- A quota that is too large, and slices.
beyond : resume 1000000 (at-root 1 sevens) ≡ resume 3 (at-root 1 sevens)
beyond = refl
one-by-one : slices 1000000 1 (at-root 1 sevens) ≡ resume 3 (at-root 1 sevens)
one-by-one = refl

------------------------------------------------------------------------
-- The two occurrences of 7, across the pause

sevens⁺ : Nat → State⁺ (Derivation [] sevens)
sevens⁺ q = resume⁺ q (start⁺ 1 [] sevens (λ v d → d))

labels-at-2 : so-far⁺ (sevens⁺ 2) ≡ (7 , inl refl) ∷ []
labels-at-2 = refl
labels-at-3 : so-far⁺ (sevens⁺ 3) ≡ (7 , inl refl) ∷ (7 , inr refl) ∷ []
labels-at-3 = refl

held : 7 ∈ values (so-far⁺ (sevens⁺ 2))
held = inl refl

-- The client holds the left 7. Afterwards it still does, at the same place, and there is another one.
still-held : carry 1 (sevens⁺ 2) held ≡ inl refl
still-held = refl
still-left : read (so-far⁺ (sevens⁺ 3)) (carry 1 (sevens⁺ 2) held) ≡ inl refl
still-left = refl
other-7 : read (so-far⁺ (sevens⁺ 3)) {7} (inr (inl refl)) ≡ inl refl → ⊥
other-7 ()

------------------------------------------------------------------------
-- No successes

barren : Tree Nat
barren = choice a fail (choice b fail fail)

barren-paused : (phase (resume 4 (at-root 2 barren)) ≡ paused) × (so-far (resume 4 (at-root 2 barren)) ≡ [])
barren-paused = refl , refl
barren-done : reported (resume 5 (at-root 2 barren)) ≡ outcome [] exhausted
barren-done = refl
barren-cut : (phase (resume 3 (at-root 1 barren)) ≡ finished cut) × (so-far (resume 3 (at-root 1 barren)) ≡ [])
barren-cut = refl , refl

barren-has-none : (v : Nat) → Derivation [] barren v → ⊥
barren-has-none = absence-by (report {n = 2} {[]} {barren} (continue 5 opened))

------------------------------------------------------------------------
-- Decisions met again, on this path or before the search

-- Fuel 1 is enough for `again`, whose height is 2. Each slice has one transition.
again-steps : slices 7 1 (at-root 1 again) ≡ state (3 ∷ 0 ∷ []) exhausted []
again-steps = refl
again-work : (work (at-root 1 again) ≡ 5) × (nodes again ≡ 7)
again-work = refl , refl

decided-before : resume 2 (start 0 ((a , true) ∷ []) again) ≡ state [] exhausted (item 0 ((a , true) ∷ []) (ret 3) ∷ [])
decided-before = refl

------------------------------------------------------------------------
-- The residual of the review: every answer is there, and only failures are left

residual : Tree Nat
residual = choice a (ret 1) (choice b fail fail)

-- One list, and three things that can be known of it. A pause is followed by more of
-- the same run. After a cut there is nothing to follow; that takes other fuel.
residual-paused : (so-far (resume 2 (at-root 2 residual)) ≡ 1 ∷ []) × (phase (resume 2 (at-root 2 residual)) ≡ paused)
residual-paused = refl , refl
residual-done : (so-far (resume 5 (at-root 2 residual)) ≡ 1 ∷ []) × (phase (resume 5 (at-root 2 residual)) ≡ finished exhausted)
residual-done = refl , refl
residual-cut : (so-far (resume 3 (at-root 1 residual)) ≡ 1 ∷ []) × (phase (resume 3 (at-root 1 residual)) ≡ finished cut)
residual-cut = refl , refl
residual-stays-cut : (q : Nat) → resume q (resume 3 (at-root 1 residual)) ≡ resume 3 (at-root 1 residual)
residual-stays-cut zero    = refl
residual-stays-cut (suc q) = refl

-- Paused, and already known to be cut: the left side met an open choice without fuel.
cut-early : Tree Nat
cut-early = choice a (choice b (ret 0) (ret 1)) (ret 2)
known : (phase (resume 2 (at-root 1 cut-early)) ≡ paused) × (seen (resume 2 (at-root 1 cut-early)) ≡ cut)
known = refl , refl

------------------------------------------------------------------------
-- The bound on what is pending is reached

deep : Tree Nat
deep = choice a (choice b (choice c (ret 0) (ret 1)) (ret 2)) (ret 3)
four-pending : pending (resume 3 (at-root 3 deep)) ≡ 4
four-pending = refl

------------------------------------------------------------------------
-- Faults at a pause. Each function does something to the state before it goes on.

-- 1. Going on from the root, with the answers kept.
restart : {A : Set} → Nat → Tree A → State A → State A
restart n t (state vs s _) = state vs s (item n [] t ∷ [])

restarted : reported (finish (restart 1 sevens (resume 2 (at-root 1 sevens)))) ≡ outcome (7 ∷ 7 ∷ 7 ∷ []) exhausted
restarted = refl

-- 2. A pause written down as a cut.
as-cut : {A : Set} → State A → State A
as-cut (state vs _ k) = state vs cut k

never-exhausted : (reported (finish (as-cut (resume 2 (at-root 1 sevens)))) ≡ outcome (7 ∷ 7 ∷ []) cut) × (search 1 [] sevens ≡ outcome (7 ∷ 7 ∷ []) exhausted)
never-exhausted = refl , refl

each-item : {A : Set} → (Item A → Item A) → State A → State A
each-item {A} f (state vs s k) = state vs s (go k)
  where
  go : List (Item A) → List (Item A)
  go []      = []
  go (i ∷ k) = f i ∷ go k

-- 3. The fuel of the whole run given to what is pending.
refuel : {A : Set} → Nat → State A → State A
refuel n = each-item λ i → item n (path i) (subtree i)

cut-late : Tree Nat
cut-late = choice a (ret 2) (choice b (ret 0) (ret 1))

refuelled : (reported (finish (refuel 1 (resume 2 (at-root 1 cut-late)))) ≡ outcome (2 ∷ 0 ∷ 1 ∷ []) exhausted) × (search 1 [] cut-late ≡ outcome (2 ∷ []) cut)
refuelled = refl , refl

-- 4. The decisions left out of the pending items: the choice on `a` is open again.
forget : {A : Set} → State A → State A
forget = each-item λ i → item (fuel i) [] (subtree i)

forgotten : (reported (finish (forget (resume 3 (at-root 2 again)))) ≡ outcome (0 ∷ 2 ∷ 3 ∷ []) exhausted) × (search 2 [] again ≡ outcome (0 ∷ 3 ∷ []) exhausted)
forgotten = refl , refl

------------------------------------------------------------------------
-- Faults at an open choice. The machine is the same but for what a choice puts on
-- the frontier.

Push : Set → Set
Push A = Nat → Decisions → ID → Tree A → Tree A → List (Item A) → List (Item A)

module By {A : Set} (push : Push A) where
  go  : Nat → State A → State A
  goC : Maybe Bool → Nat → List A → Status → Nat → Decisions → ID → Tree A → Tree A → List (Item A) → State A
  go zero    σ                                        = σ
  go (suc q) (state vs s [])                          = state vs s []
  go (suc q) (state vs s (item n δ (ret v) ∷ k))        = go q (state (v ∷ vs) s k)
  go (suc q) (state vs s (item n δ (choice i l r) ∷ k)) = goC (decided i δ) q vs s n δ i l r k
  go (suc q) (state vs s (item n δ fail ∷ k))           = go q (state vs s k)
  goC (just false) q vs s n       δ i l r k = go q (state vs s (item n δ l ∷ k))
  goC (just true)  q vs s n       δ i l r k = go q (state vs s (item n δ r ∷ k))
  goC nothing      q vs s zero    δ i l r k = go q (state vs cut k)
  goC nothing      q vs s (suc n) δ i l r k = go q (state vs s (push n δ i l r k))

proper leak right-first : {A : Set} → Push A
proper      n δ i l r k = item n ((i , false) ∷ δ) l ∷ item n ((i , true) ∷ δ) r ∷ k
-- 5. The right side gets the store that the left side was given.
leak        n δ i l r k = item n ((i , false) ∷ δ) l ∷ item n ((i , false) ∷ δ) r ∷ k
-- 6. The right side first. All answers are there, in another order.
right-first n δ i l r k = item n ((i , true) ∷ δ) r ∷ item n ((i , false) ∷ δ) l ∷ k

-- So a difference comes from what is pushed, and from nothing else.
module _ {A : Set} where
  proper-is-resume  : (q : Nat) (σ : State A) → By.go proper q σ ≡ resume q σ
  proper-is-resumeC : (d : Maybe Bool) (q : Nat) (vs : List A) (s : Status) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A) (k : List (Item A))
                    → By.goC proper d q vs s n δ i l r k ≡ resume q (advanceC d vs s n δ i l r k)
  proper-is-resume zero    σ                                        = refl
  proper-is-resume (suc q) (state vs s [])                          = refl
  proper-is-resume (suc q) (state vs s (item n δ (ret v) ∷ k))        = proper-is-resume q _
  proper-is-resume (suc q) (state vs s (item n δ (choice i l r) ∷ k)) = proper-is-resumeC (decided i δ) q vs s n δ i l r k
  proper-is-resume (suc q) (state vs s (item n δ fail ∷ k))           = proper-is-resume q _
  proper-is-resumeC (just false) q vs s n       δ i l r k = proper-is-resume q _
  proper-is-resumeC (just true)  q vs s n       δ i l r k = proper-is-resume q _
  proper-is-resumeC nothing      q vs s zero    δ i l r k = proper-is-resume q _
  proper-is-resumeC nothing      q vs s (suc n) δ i l r k = proper-is-resume q _

leaked : reported (By.go leak 5 (at-root 1 again)) ≡ outcome (0 ∷ 2 ∷ []) exhausted
leaked = refl

-- Where no choice is met again the leak doesn't show.
leak-unseen : reported (By.go leak 5 (at-root 2 cut-early)) ≡ search 2 [] cut-early
leak-unseen = refl

turned : reported (By.go right-first 5 (at-root 2 cut-early)) ≡ outcome (2 ∷ 1 ∷ 0 ∷ []) exhausted
turned = refl
