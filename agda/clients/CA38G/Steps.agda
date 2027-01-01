{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38G, single steps of CA37G's walk, for any members and any solve: what a budget leaves, and a list of what it pays for. `Entry` is what is noted
-- about a solve.
module CA38G.Steps where

open import Kics.Base
open import Kics.Bag using (trans ; cong)
open import CA15C.Finite using (size)
open import CA23F.Numbers using (+-suc)
open import CA37G.Walk

module One {X : Set} (meet : X → X → Maybe (X × Nat)) where
  open Walk meet

  left : Solved-one → Work
  left (solved-one _ V) = V

  -- The local functions of `step` and `go`, with names
  wrapped : Nat → Member → Solved-one → List Member → Solved-one
  wrapped s a (solved-one e V) rest = solved-one e (wrap s a V rest)

  step-within : (s : Nat) (a : Member) (W : Open) (rest : List Member) → step (within s a W rest) ≡ wrapped s a (step W) rest
  step-within s a W rest with step W
  ... | solved-one e V = refl

  -- What one solve leaves
  after-step : Open → Work
  after-step W = left (step W)

  after-within : (s : Nat) (a : Member) (W : Open) (rest : List Member) → after-step (within s a W rest) ≡ wrap s a (after-step W) rest
  after-within s a W rest = trans (cong left (step-within s a W rest)) (on (step W))
    where
    on : (r : Solved-one) → left (wrapped s a r rest) ≡ wrap s a (left r) rest
    on (solved-one e V) = refl

  go-on : Nat → Solved-one → (low high paid empty : Nat) → State
  go-on g (solved-one x V) l h p e = go g V l h (suc p) (x + e)

  go-still : (g : Nat) (W : Open) (l h p e : Nat) → go (suc g) (still W) l h p e ≡ go-on g (step W) l h p e
  go-still g W l h p e with step W
  ... | solved-one x V = refl

module Steps {X : Set} (meet : X → X → Maybe (X × Nat)) {Entry : Set} (entry : Walk.Open meet → Entry) where
  open Walk meet
  open One meet public

  log : Nat → Work → List Entry
  log zero    W         = []
  log (suc g) (done s)  = []
  log (suc g) (still W) = entry W ∷ log g (after-step W)

  -- What the budget leaves
  leaves : Nat → Work → Work
  leaves zero    W         = W
  leaves (suc g) (done s)  = done s
  leaves (suc g) (still W) = leaves g (after-step W)

  leaves-right : (g : Nat) (W : Work) (l h p e : Nat) → work (go g W l h p e) ≡ leaves g W
  leaves-right zero    W         l h p e = refl
  leaves-right (suc g) (done s)  l h p e = refl
  leaves-right (suc g) (still W) l h p e = trans (cong work (go-still g W l h p e)) (on (step W))
    where
    on : (r : Solved-one) → work (go-on g r l h p e) ≡ leaves g (left r)
    on (solved-one x V) = leaves-right g V l h (suc p) (x + e)

  -- One entry for each solve that is paid
  log-paid : (g : Nat) (W : Work) (l h p e : Nat) → paid (go g W l h p e) ≡ size (log g W) + p
  log-paid zero    W         l h p e = refl
  log-paid (suc g) (done s)  l h p e = refl
  log-paid (suc g) (still W) l h p e = trans (cong paid (go-still g W l h p e)) (on (step W))
    where
    on : (r : Solved-one) → paid (go-on g r l h p e) ≡ suc (size (log g (left r))) + p
    on (solved-one x V) = trans (log-paid g V l h (suc p) (x + e)) (+-suc (size (log g V)) p)

  -- A stop anywhere: the log goes on where it was.
  log-in-parts : (g k : Nat) (W : Work) → log (g + k) W ≡ log g W ++ log k (leaves g W)
  log-in-parts zero    k       W         = refl
  log-in-parts (suc g) zero    (done s)  = refl
  log-in-parts (suc g) (suc k) (done s)  = refl
  log-in-parts (suc g) k       (still W) = cong (entry W ∷_) (log-in-parts g k (left (step W)))
