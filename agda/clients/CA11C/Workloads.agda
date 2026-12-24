{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11C, two families of trees written by hand, with k choices on a path. They
-- show what the generated programs don't: words that share no memory, and words that
-- part only after a long common prefix. The answers are those of `upTo k`.
module CA11C.Workloads where

open import Kics.Base
open import Kics.Runtime
open import CA10C.Chains using (chain; along; prefix)
open import CA11C.Deep using (calls-tree)

-- The words of `calls k n`, each a list of its own.
own : Nat → Nat → Tree Nat
own k n = chain (along prefix (suc n) k)

-- n common bits; then no word begins another one.
ones : Nat → ID
ones zero    = false ∷ []
ones (suc d) = true ∷ ones d

after : Nat → ID → ID
after zero    i = i
after (suc n) i = false ∷ after n i

far : Nat → Nat → Tree Nat
far k n = chain (along (λ d → after n (ones d)) 0 k)

_ : own 3 2 ≡ calls-tree 3 2
_ = refl

_ : far 3 2 ≡ choice (false ∷ false ∷ false ∷ []) (ret 3)
             (choice (false ∷ false ∷ true ∷ false ∷ []) (ret 2)
             (choice (false ∷ false ∷ true ∷ true ∷ false ∷ []) (ret 1) (ret 0)))
_ = refl
