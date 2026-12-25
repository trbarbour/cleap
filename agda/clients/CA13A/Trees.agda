{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13A, the trees. The bushy ones name each choice by its supply, as the generator does. The chains number
-- their choices in binary, so that a name stays short and looking it up doesn't hide what is measured.
-- CA10F.Workload's generated programs are used beside these.
module CA13A.Trees where

open import Kics.Base
open import Kics.Runtime
open import CA10D.Workloads using (bushy)

-- 2^d leaves, and no answer at any of them.
barren : Nat → Supply → Tree Nat
barren zero    s = fail
barren (suc d) s = choice (ident s) (barren d (left s)) (barren d (right s))

-- `k` choices, one below the left side of the other. With less fuel than that, a cut.
overrun : Nat → Supply → Tree Nat
overrun zero    s = ret 0
overrun (suc k) s = choice (ident s) (overrun k (left s)) fail

-- `bushy` with a cut before each answer: a leaf needs one unit of fuel for its answer, and two for what stands
-- on its left.
holed : Nat → Nat → Supply → Tree Nat
holed zero    a s = choice (ident s) (choice (ident (left s)) fail fail) (ret a)
holed (suc d) a s = choice (ident s) (holed d (a + a) (left s)) (holed d (suc (a + a)) (right s))

next-name : ID → ID
next-name []          = true ∷ []
next-name (false ∷ i) = true ∷ i
next-name (true ∷ i)  = false ∷ next-name i

-- n + 1 answers on one long path. On the right, each answer stands left of all that follow it. On the left, the
-- first answer stands below n choices.
rightward leftward : Nat → ID → Tree Nat
rightward zero    i = ret 0
rightward (suc n) i = choice i (ret (suc n)) (rightward n (next-name i))
leftward zero    i = ret 0
leftward (suc n) i = choice i (leftward n (next-name i)) (ret (suc n))

data Shape : Set where
  full empty late cut-left cuts right-chain left-chain : Shape

-- Fuel `suc d` is just enough for the bushy sides, and `d` for a chain of `d` choices.
grow : Shape → Nat → Tree Nat
grow full        d = bushy (suc d) 0 []
grow empty       d = barren (suc d) []
grow late        d = choice [] (barren d (left [])) (ret 1)
grow cut-left    d = choice [] (overrun (suc d) (left [])) (bushy d 1 (right []))
grow cuts        d = holed d 0 []
grow right-chain d = rightward d []
grow left-chain  d = leftward d []

------------------------------------------------------------------------
-- What the search finds on small ones

_ : search 2 [] (grow full 1) ≡ outcome (0 ∷ 1 ∷ 2 ∷ 3 ∷ []) exhausted
_ = refl
_ : search 2 [] (grow empty 1) ≡ outcome [] exhausted
_ = refl
_ : search 2 [] (grow late 1) ≡ outcome (1 ∷ []) exhausted
_ = refl
_ : search 2 [] (grow cut-left 1) ≡ outcome (2 ∷ 3 ∷ []) cut
_ = refl
_ : search 2 [] (grow cuts 1) ≡ outcome (0 ∷ 1 ∷ []) cut
_ = refl
_ : search 3 [] (grow right-chain 3) ≡ outcome (3 ∷ 2 ∷ 1 ∷ 0 ∷ []) exhausted
_ = refl
_ : search 3 [] (grow left-chain 3) ≡ outcome (0 ∷ 1 ∷ 2 ∷ 3 ∷ []) exhausted
_ = refl
