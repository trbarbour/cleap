{-# OPTIONS --safe --cubical-compatible #-}

-- INSPECTION: what reflection keeps of a shared binding.
module Kics.Sharing where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime
open import Kics.Lift
open import Kics.Examples
open import Kics.Tests using (numbers)
open import Agda.Builtin.Reflection using (Name; Definition; Term; TC; getDefinition; quoteTC; unify)

macro
  definitionOf : Name → Term → TC ⊤
  definitionOf f hole = getDefinition f >>= λ d → quoteTC d >>= unify hole

  -- A macro receives its argument already elaborated.
  argument : Term → Term → TC ⊤
  argument t hole = quoteTC t >>= unify hole

twoCoins : Nat
twoCoins = coin + coin

-- The smallest counterexample. The two programs differ in the source and have
-- the same definition by the time any reflected program can look.
let-is-lost : definitionOf letCoin ≡ definitionOf twoCoins
let-is-lost = refl

let-is-lost-in-macros : argument (let x = coin in x + x) ≡ argument (coin + coin)
let-is-lost-in-macros = refl

-- An applied lambda is reduced away in the same manner. The binder needs its
-- type: in the cubical modes a bare `λ x` might also be a path.
beta-is-lost : argument ((λ (x : Nat) → x + x) coin) ≡ argument (coin + coin)
beta-is-lost = refl

-- So lifting without the check on copies gives the wrong answers for `letCoin`:
-- the contract asks for 0 and 2.
unquoteDecl letCoinᴸ = liftFunWith accept-copies Γ₂ (quote letCoin) letCoinᴸ

let-goes-wrong : numbers 2 letCoinᴸ ≡ outcome (0 ∷ 1 ∷ 1 ∷ 2 ∷ []) exhausted
let-goes-wrong = refl
