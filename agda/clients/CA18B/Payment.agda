{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18B, the landed query of step CA11H: at most `b` coins of one unit and `c` of
-- two that pay `t`. Its guard is read from the source term that `certify` generated.
-- What the pruned search returns has step CA8's certificate for that term.
module CA18B.Payment where

open import Kics.Base
open import Kics.Bag using (trans; subst; sym)
open import Kics.Runtime hiding (run)
open import Kics.Types
open import Kics.Examples using (upToᴸ; upToᴱ)
open import Link.Read using (Envᴸ)
open import Meaning.Demand hiding (join)
open import Search.Certificate
open import Search.Programs using (numᴸ)
open import CA11H.Workload
open import CA11H.Linked using (source-of; certified)
open import CA15E.Prune using (finish)
open import CA18B.Syntax
open import CA18B.Hints
open import CA18B.Justified
open import CA18B.Pruned

------------------------------------------------------------------------
-- The guard, as the reader finds it in the generated term. Nothing is copied by hand.

Reads : Maybe Guard → Set
Reads (just _) = ⊤
Reads nothing  = ⊥

the : (m : Maybe Guard) → Reads m → Guard
the (just g) _ = g

payment : Guard
payment = the (guard-of changeᴱ) tt

-- `x + (y + y)`, against the first parameter
seen : (Guard.sum payment ≡ at (there here) ⊕ (at here ⊕ at here)) × (Guard.owed payment ≡ there (there (there (there here))))
seen = refl , refl

-- The generated term is its bindings around this very guard. So the reader took no
-- other function for `settled`, `minus` or `+`.
term-seen : changeᴱ ≡ bindᵉ (call upToᴱ (ε ▹ var (there here))) (bindᵉ (call upToᴱ (ε ▹ var (there here))) (guard-term payment (pairᵉ (var (there here)) (var here))))
term-seen = refl

------------------------------------------------------------------------
-- The two numbers, at the generator's places in the supply, and the tree that is searched

ones twos : Nat → Natᴸ
ones b = upToᴸ (left (left (left []))) (numᴸ b)
twos c = upToᴸ (left (left (right (left [])))) (numᴸ c)

numbers : (t b c : Nat) → Envᴸ (Guard.scope payment)
numbers t b c = ((((tt , numᴸ t) , numᴸ b) , numᴸ c) , ones b) , twos c

-- The generated program is the guard, for all three numbers.
tree-seen : (t b c : Nat) → tree tied t b c ≡ guarded (Guard.sum payment) (right (right (left []))) t (numbers t b c) (pairᴸ (ones b) (twos c))
tree-seen t b c = refl

keys-of : (b c : Nat) → List ID
keys-of b c = keysᴺ (ones b) ++ keysᴺ (twos c)

------------------------------------------------------------------------
-- The pruned search

module _ (t b c k m : Nat) where

  open Pruning (Guard.sum payment) (right (right (left []))) t (numbers t b c) (pairᴸ (ones b) (twos c)) (keys-of b c) k m public

  private
    ks = keys-of b c
    x-covered : Coveredᴺ ks (ones b)
    x-covered = covered-more (keysᴺ (ones b)) ks (known-first (keysᴺ (ones b)) (keysᴺ (twos c))) (ones b) (own-keys (ones b))
    y-covered : Coveredᴺ ks (twos c)
    y-covered = covered-more (keysᴺ (twos c)) ks (known-second (keysᴺ (ones b)) (keysᴺ (twos c))) (twos c) (own-keys (twos c))

    inside : Coveredᴱ ks (Guard.scope payment) (numbers t b c)
    inside = ((((tt , numeral-covered ks t) , numeral-covered ks b) , numeral-covered ks c) , x-covered) , y-covered

  settled-report : Outcome (Nat × Nat)
  settled-report = finish (size ks) (key ks) k pruned

  same-result : settled-report ≡ result tied t b c m
  same-result = outcome-kept (covered-value ks (numbers t b c) inside) (pair-covered ks (ones b) (twos c) x-covered y-covered)

  -- The certificate of the unpruned search, for what the pruned one says when settled
  pruned-certified : Certificate {nat ⊗ nat} (source-of tied t b c) (tree tied t b c) m settled-report
  pruned-certified = subst (Certificate {nat ⊗ nat} (source-of tied t b c) (tree tied t b c) m) (sym same-result) (certified tied t b c m)
