{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33N, the theorem: every session is CA32N's, step by step: replies, streams, visits
-- that were declared, and the shelf after each step. So all that CA32N proves holds here too.
module CA33N.ShelfRight where

open import Kics.Base
open import Kics.Bag using (Dec ; yes ; no ; Discrete ; cong ; subst ; sym ; trans)
open import Kics.Runtime
open import CA22J.Continue using (Client)
open import CA23R.Serve using (Going ; Gives)
import CA32N.Shelf as Before
open Before using (Limits)
import CA32N.ShelfRight as Fine-before
open import CA33N.Equal using (Agree ; both-yes ; both-no ; agree)
import CA33N.Shelf as Now

module Shelves {L B : Set} (same? : Discrete L) (tree-of : L → Tree B) where
  open Before.Shelves same? tree-of using (Label ; Found ; Shelf ; Entry ; kept ; promised)
  private
    module Old = Before.Shelves same? tree-of
    module New = Now.Shelves same? tree-of

  same-labels : (x y : Label) → Agree (New.same-label x y) (Old.same-label x y)
  same-labels x y = agree Old.same-label (New.same-label x y) (Old.same-label x y)

  same-shelf   : (x : Label) (S : Shelf) → New.take-out x S ≡ Old.take-out x S
  same-one     : {x y : Label} {d e : Dec (y ≡ x)} → Agree d e → (f : Found y) (S : Shelf) → New.this-one d f S ≡ Old.this-one e f S
  same-promise : {x y : Label} {d e : Dec (y ≡ x)} → Agree d e → (w : Nat) (S : Shelf) → New.this-promise d w S ≡ Old.this-promise e w S
  same-shelf x []                 = refl
  same-shelf x (kept y f ∷ S)     = same-one (same-labels y x) f S
  same-shelf x (promised y w ∷ S) = same-promise (same-labels y x) w S
  same-one         (both-yes refl) f S = refl
  same-one {x} {y} both-no         f S = cong (λ r → fst r , kept y f ∷ snd r) (same-shelf x S)
  same-promise         (both-yes _) w S = refl
  same-promise {x} {y} both-no      w S = cong (λ r → fst r , promised y w ∷ snd r) (same-shelf x S)

module Calls {L A B C : Set} (same? : Discrete L) (tree-of : L → Tree B) (go : Going A B C) (m : Limits) where
  open Before.Calls {A = A} same? tree-of go m using (Shelf ; Call ; Step ; a-call ; settling ; served)
  private
    module Old = Before.Calls {A = A} same? tree-of go m
    module New = Now.Calls {A = A} same? tree-of go m

  same-call : (c : Call) (S : Shelf) → New.one-call c S ≡ Old.one-call c S
  same-call c S = cong (λ r → served c r S) (Shelves.same-shelf same? tree-of (Call.about c) S)

  same-step : (p : Step) (S : Shelf) → New.one-step p S ≡ Old.one-step p S
  same-step (a-call c) S = cong (λ r → inl (fst r) , snd r) (same-call c S)
  same-step settling   S = refl

  same-session : (ps : List Step) (S : Shelf) → New.session ps S ≡ Old.session ps S
  same-session []       S = refl
  same-session (p ∷ ps) S = trans (cong (λ r → r ∷ New.session ps (snd r)) (same-step p S)) (cong (Old.one-step p S ∷_) (same-session ps (snd (Old.one-step p S))))

  -- What CA32N proves of its sessions, for one from the empty shelf: replies, declared visits
  -- and limits
  still-fine : (W : Client A B C) (g : Gives go W) (ps : List Step) → Fine-before.All-fine same? tree-of go m W g ps (New.session ps [])
  still-fine W g ps = subst (Fine-before.All-fine same? tree-of go m W g ps) (sym (same-session ps [])) (Fine-before.from-empty same? tree-of go m W g ps)
