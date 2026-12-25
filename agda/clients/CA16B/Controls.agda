{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA16B, closed trees with releases written by hand; a run whose values are right
-- and whose names are wrong; and states that are used twice.
module CA16B.Controls where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA11C.Compressed using (Trie; leaf; node; put)
open import CA11C.Agreement using (left-successor; right-successor) renaming (start to nothing-decided)
open import CA11E.Price using (price)
open import CA11F.Controls using (sevens; cut-late; a)
open import CA11F.Labelled as LL using (Entry)
open import CA11F.Machine as L using (paused; finished)
open import CA13B.Controls using (root; far0; far1; single)
open import CA13B.Machine
open import CA13B.Simulation using (_≈_; opened)
open import CA13C.Controls using (both-sides; early; to-the-cut)
open import CA13C.Delivery as LD using (go; take; Trace; closing)
open import CA16B.Names
open import CA16B.Once
open import CA16B.Run

private
  plain : {x : Tree Nat} (v : Nat) → Derivation [] x v → Derivation [] x v
  plain v d = d

------------------------------------------------------------------------
-- Two equal answers, released apart, with idle runs and repeated releases

module Sevens = Received 1 sevens (plain {sevens}) (λ _ _ _ e → e)

idly : Trace
idly = go 0 ∷ take ∷ go 2 ∷ go 0 ∷ take ∷ take ∷ go 1 ∷ take ∷ []

idly-seen : views idly (root 1 sevens)
          ≡ view nothing paused 1 ∷ view (just []) paused 1 ∷ view nothing paused 1 ∷ view nothing paused 1 ∷ view (just (7 ∷ [])) paused 1
          ∷ view (just []) paused 1 ∷ view nothing (finished exhausted) 0 ∷ view (just (7 ∷ [])) (finished exhausted) 0 ∷ []
idly-seen = refl

idly-names : Sevens.given idly ≡ (7 , inl refl) ∷ (7 , inr refl) ∷ []
idly-names = refl

each-once : (d : Derivation [] sevens 7) → Sevens.ExactlyOnce idly d
each-once = Sevens.exactly-once-all idly (tt , refl) tt

------------------------------------------------------------------------
-- Four equal answers under two keys that part after 20 bits. The right side waits while
-- the left one splits its node, and each release is one answer.

fours : Tree Nat
fours = choice far0 (choice far1 (ret 7) (ret 7)) (choice far1 (ret 7) (ret 7))

module Fours = Received 2 fours (plain {fours}) (λ _ _ _ e → e)

apart-by-one : Trace
apart-by-one = go 3 ∷ take ∷ go 1 ∷ take ∷ go 2 ∷ take ∷ go 1 ∷ take ∷ []

fours-given : releases apart-by-one (root 2 fours) ≡ (7 ∷ []) ∷ (7 ∷ []) ∷ (7 ∷ []) ∷ (7 ∷ []) ∷ []
fours-given = refl

fours-names : Fours.given apart-by-one ≡ (7 , inl (inl refl)) ∷ (7 , inl (inr refl)) ∷ (7 , inr (inl refl)) ∷ (7 , inr (inr refl)) ∷ []
fours-names = refl

-- What waited on the right after the first release still has a store of its own.
right-store : frontier (after (go 3 ∷ take ∷ go 1 ∷ take ∷ []) (root 2 fours)) ≡ item 1 (single far0 true) (choice far1 (ret 7) (ret 7)) ∷ []
right-store = refl

------------------------------------------------------------------------
-- Values are too weak. After one transition the two items of `sevens` get each other's
-- names. The erased states are equal, and so is all that a client sees later.

halved crossed : State⁺ (Derivation [] sevens)
halved  = resume⁺ 1 Sevens.begun⁺
crossed = state⁺ [] exhausted (item⁺ 0 (put a false leaf) (ret 7) (λ _ → inr) ∷ item⁺ 0 (put a true leaf) (ret 7) (λ _ → inl) ∷ [])

crossed-unseen : (erase crossed ≡ erase halved) × ((τ : Trace) → views τ (erase crossed) ≡ views τ (erase halved))
crossed-unseen = refl , λ τ → refl

crossed-names : (given-from (go 1 ∷ take ∷ go 1 ∷ take ∷ []) crossed ≡ (7 , inr refl) ∷ (7 , inl refl) ∷ [])
              × (given-from (go 1 ∷ take ∷ go 1 ∷ take ∷ []) halved  ≡ (7 , inl refl) ∷ (7 , inr refl) ∷ [])
crossed-names = refl , refl

-- The reference after the same transition.
halvedᴸ : LL.State⁺ (Derivation [] sevens)
halvedᴸ = LL.resume⁺ 1 (LL.start⁺ 1 [] sevens (plain {sevens}))

-- CA13B's relation holds for the crossed state, and the one with names doesn't.
too-weak : (erase crossed ≈ LL.erase halvedᴸ) × (crossed ≈⁺ halvedᴸ → ⊥)
too-weak = forget-names halved halvedᴸ (resume-alike⁺ 1 _ _ (start-alike⁺ 1 {leaf} {[]} nothing-decided sevens (plain {sevens}))) , wrong
  where
  other : _≡_ {A = Derivation [] sevens 7} (inr refl) (inl refl) → ⊥
  other ()
  first-of : List (Entry (Derivation [] sevens)) → Derivation [] sevens 7
  first-of []             = inl refl
  first-of ((7 , d) ∷ es) = d
  first-of (_ ∷ es)       = inl refl
  wrong : crossed ≈⁺ halvedᴸ → ⊥
  wrong u = other (cong first-of (_≈⁺_.entries≡ (resume-alike⁺ 1 crossed halvedᴸ u)))

------------------------------------------------------------------------
-- Cuts

-- One path was cut, and another one is still pending.
cut-and-pending : (releases to-the-cut (root 2 early) ≡ (0 ∷ []) ∷ [])
                × (after to-the-cut (root 2 early) ≡ state [] cut (item 1 (put a true leaf) (ret 2) ∷ []))
                × (phase (after to-the-cut (root 2 early)) ≡ paused)
                × (Settled (after to-the-cut (root 2 early)) → ⊥)
cut-and-pending = refl , refl , refl , λ { (() , _) }

-- Settled at a cut: 0 and 2 were given, each once, and 1 costs more than the fuel.
module Early = Received 2 early (plain {early}) (λ _ _ _ e → e)

to-the-end : Trace
to-the-end = go 4 ∷ take ∷ go 1 ∷ take ∷ []

settled-cut : Settled (after to-the-end (root 2 early))
            × (seen (after to-the-end (root 2 early)) ≡ cut)
            × (releases to-the-end (root 2 early) ≡ (0 ∷ []) ∷ (2 ∷ []) ∷ [])
            × (price {v = 1} [] early (inl (inr (inl refl))) ≡ 3)
settled-cut = (tt , refl) , refl , refl , refl

zero-once : Early.ExactlyOnce to-the-end {0} (inl (inl refl))
zero-once = Early.exactly-once to-the-end (tt , refl) (inl (inl refl)) tt

two-once : Early.ExactlyOnce to-the-end {2} (inr refl)
two-once = Early.exactly-once to-the-end (tt , refl) (inr refl) tt

one-never : 1 ∈ delivered to-the-end (root 2 early) → ⊥
one-never (inl ())
one-never (inr (inl ()))
one-never (inr (inr ()))

------------------------------------------------------------------------
-- Finished, and the answers are still in the state

full : (phase (after (go 3 ∷ []) (root 1 sevens)) ≡ finished exhausted)
     × (releases (go 3 ∷ []) (root 1 sevens) ≡ [])
     × (so-far (after (go 3 ∷ []) (root 1 sevens)) ≡ 7 ∷ 7 ∷ [])
     × (Settled (after (go 3 ∷ []) (root 1 sevens)) → ⊥)
     × Settled (after (go 3 ∷ take ∷ []) (root 1 sevens))
full = refl , refl , refl , (λ { (_ , ()) }) , (tt , refl)

------------------------------------------------------------------------
-- States used twice

-- One answer waits in it and one is pending.
halfway : State Nat
halfway = resume 2 (root 1 sevens)

-- The client takes the first 7, and goes on from the state before that.
again : fst (collect halfway) ++ delivered (go 1 ∷ take ∷ []) halfway ≡ 7 ∷ 7 ∷ 7 ∷ []
again = refl

-- It is the LEFT 7 that comes twice.
halfway⁺ : State⁺ (Derivation [] sevens)
halfway⁺ = resume⁺ 2 Sevens.begun⁺

again-names : (erase halfway⁺ ≡ halfway) × (so-far⁺ halfway⁺ ++ given-from (go 1 ∷ take ∷ []) halfway⁺ ≡ (7 , inl refl) ∷ (7 , inl refl) ∷ (7 , inr refl) ∷ [])
again-names = refl , refl

-- The old state is not damaged by going on from it. Two ways to the end from one paused
-- state of `fours` give the same answers, though the left side's stores were made anew.
twice-from : State Nat
twice-from = resume 1 (root 2 fours)

unharmed : (delivered (closing 9) twice-from ≡ 7 ∷ 7 ∷ 7 ∷ 7 ∷ []) × (delivered (go 2 ∷ take ∷ closing 9) twice-from ≡ 7 ∷ 7 ∷ 7 ∷ 7 ∷ [])
unharmed = refl , refl

-- A release that the client drops is gone, also here.
dropped : delivered (closing 1) (emptied halfway) ≡ 7 ∷ []
dropped = refl
