{-# OPTIONS --safe --cubical-compatible #-}

-- Small cases by computation, and trees on which a count that knew only the depth, or
-- only the number of choices, would be wrong.
module CA10C.Examples where

open import Kics.Base
open import Kics.Runtime
open import Search.Programs using (up-to; tree)
open import CA10C.Count
open import CA10C.Chains
open import CA10C.Formula using (total)

counts : {A : Set} → Nat → Tree A → Cost
counts f t = fst (searchᶜ f [] t)

query : Nat → Nat → Cost
query n f = counts f (tree (up-to n))

_ : query 0 0 ≡ cost 0 0 0
_ = refl
_ : query 1 1 ≡ cost 0 0 0
_ = refl
_ : query 2 2 ≡ cost 1 1 1
_ = refl
_ : query 3 3 ≡ cost 3 5 3
_ = refl
_ : query 6 6 ≡ cost 15 55 15
_ = refl
-- More fuel than choices costs nothing.
_ : query 6 60 ≡ query 6 6
_ = refl

-- A cut. With fuel 0 the first choice is looked up in the empty store. With fuel 2 of 6
-- the third lookup is made, and costs its 2 bindings and 4 bits, before the search stops.
_ : query 6 0 ≡ cost 0 0 0
_ = refl
_ : query 6 1 ≡ cost 1 1 1
_ = refl
_ : query 6 2 ≡ cost 3 5 3
_ = refl

-- The first identifier again, below two others: the newest bindings are passed, and the
-- oldest is found. No depth is charged for what is found early.
a b c : ID
a = false ∷ []
b = false ∷ true ∷ false ∷ []
c = true ∷ []

oldest newest : Tree Nat
oldest = choice a fail (choice b fail (choice c fail (choice a (ret 1) (ret 2))))
newest = choice a fail (choice b fail (choice c fail (choice c (ret 1) (ret 2))))

-- b with a: 1 bit. c with b and with a: none. a with c, b and a: 0, 1 and 1.
_ : searchᶜ 3 [] oldest ≡ (cost 6 3 6 , outcome (2 ∷ []) exhausted)
_ = refl
-- The last lookup compares c with c alone: 1 bit.
_ : searchᶜ 3 [] newest ≡ (cost 4 2 4 , outcome (2 ∷ []) exhausted)
_ = refl
-- Taking every choice for an open one gives another answer, and needs more fuel.
_ : unlooked 4 oldest ≡ outcome (1 ∷ 2 ∷ []) exhausted
_ = refl

-- Four choices on each path in all three, with identifiers of the same lengths: the
-- bindings and ends agree, and the bits don't.
_ : counts 4 (chain (along prefix 0 4)) ≡ cost 6 14 6
_ = refl
_ : counts 4 (chain (along half 0 4)) ≡ cost 6 4 6
_ = refl
_ : counts 4 (chain (along scattered 0 4)) ≡ cost 6 2 6
_ = refl

-- Two branches that both go on: each has its own copy of the store, and each looks up.
_ : counts 2 (choice a (choice b (ret 0) (ret 1)) (choice b (ret 2) (ret 3))) ≡ cost 2 2 2
_ = refl
