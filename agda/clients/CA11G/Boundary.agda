{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11G, part 4. Where the source side stops: a match on a pair. The generator
-- lifts it, and the same link holds, since all the generated equations are there. But
-- `certify` refuses it (test/refused/MatchOnPair.agda): the source language has no
-- term that takes a pair apart, and so there is no translation to name.
module CA11G.Boundary where

open import Kics.Base
open import Kics.Bag
open import Kics.Source
open import Kics.Runtime
open import Kics.Lift
open import Kics.Examples hiding (one)
open import Meaning.Demand using (nat)
open import Link.Read using (Lifted)
open import CA11G.Match using (Asks; observe-asks; two)

choose : Pair → Nat
choose (pair a b) = a ⁇ b

unquoteDecl chooseᴸ = liftFun Γ₂ (quote choose) chooseᴸ

Fields : Set
Fields = Natᴸ × Natᴸ

forceᴾ : Pairᴸ → Tree Fields
forceᴾ (pairᴸ a b)     = ret (a , b)
forceᴾ (choiceᴾ i l r) = choice i (forceᴾ l) (forceᴾ r)
forceᴾ failᴾ           = fail

-- What is used is the generated equations, by `refl`, and that the observer asks.
pair-match-is-bind : {V : Set} {O : Natᴸ → Tree V} → Asks nat O → (s : Supply) (t : Pairᴸ)
                   → O (chooseᴸ s t) ≡ (forceᴾ t >>=ᵀ λ { (a , b) → O (chooseᴸ s (pairᴸ a b)) })
pair-match-is-bind o s (pairᴸ a b)     = refl
pair-match-is-bind o s (choiceᴾ i l r) = trans (Asks.at-choice o i _ _) (two (choice i) (pair-match-is-bind o s l) (pair-match-is-bind o s r))
pair-match-is-bind o s failᴾ           = Asks.at-fail o failᴺ refl

_ : (s : Supply) (a b : Natᴸ) → chooseᴸ s (pairᴸ a b) ≡ choiceᴺ (ident s) a b
_ = λ s a b → refl
