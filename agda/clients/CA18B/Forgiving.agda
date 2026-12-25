{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18B, a control: `change` with a subtraction that stops at zero. Its generated
-- term differs from that of `change` in this one callee, and an overpaid sum passes.
module CA18B.Forgiving where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime hiding (run)
open import Kics.Examples
open import Kics.Types
open import Link.Certify
open import Meaning.Demand hiding (join)
open import Search.Programs using (numᴸ)
open import CA11H.Workload using (settled; settledᴱ)
open import CA11H.Lenient using (monus; monusᴱ; R-lenient)
open import CA18B.Payment using (payment)
open import CA18B.Syntax

forgiving : Nat → Nat → Nat → Pair
forgiving t b c = bind x ⇐ upTo b inn (bind y ⇐ upTo c inn settled (monus t (x + (y + y))) (pair x y))

unquoteDecl forgivingᴸ forgivingᴱ R-forgiving = certify R-lenient (quote forgiving) forgivingᴸ forgivingᴱ R-forgiving

-- Only the callee is another one.
term-seen : forgivingᴱ ≡ bindᵉ (call upToᴱ (ε ▹ var (there here))) (bindᵉ (call upToᴱ (ε ▹ var (there here)))
  (call settledᴱ (ε ▹ call monusᴱ (ε ▹ var (Guard.owed payment) ▹ term (Guard.sum payment)) ▹ pairᵉ (var (there here)) (var here))))
term-seen = refl

-- The same place in the supply as `change`, so the numbers have the same keys
tree-of : (t b c : Nat) → Tree (Nat × Nat)
tree-of t b c = observePair (forgivingᴸ (left []) (numᴸ t) (numᴸ b) (numᴸ c))
