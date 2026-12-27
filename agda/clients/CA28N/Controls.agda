{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28N, closed cases with results written by hand: the work before the first answer when no
-- pair is accepted, when the first one is, and behind a long way without one; and bounds that miss
-- one of the parts.
module CA28N.Controls where

open import Agda.Builtin.Nat using (_*_)
open import Kics.Base
open import Kics.Runtime
open import CA13A.Stream using (Stream ; yield ; done)
open import CA20L.Product using (pair)
open import CA23R.Routes using (Check ; no-check ; one-check ; each-time ; going-on ; over ; flat)
open import CA28N.Bound
open import CA28N.Client
open import CA28N.First
open import CA28N.Later
open import CA28N.Latency

private variable
  A B C : Set

checks : (Check → Set) → Set
checks P = P no-check × (P one-check × P each-time)

call : (A × B → Tree C) → Check → Nat → Decisions → Tree A → Tree B → Later C
call more = Measured.unknown (going-on more) (looking more)

b : ID
b = true ∷ []

zero-one five : Tree Nat
zero-one = choice a (ret 0) (ret 1)
five     = ret 5

all-pairs no-pair only-one : Nat × Nat → Bool
all-pairs _ = true
no-pair   _ = false
only-one (suc zero , _) = true
only-one _              = false

------------------------------------------------------------------------
-- 1. The first pair is accepted: the choice, 0, 5 and the test.

at-once : checks λ c → call (testing all-pairs) c 3 [] zero-one five ≡ work (work (work (work (ready (yield (0 , 5) (yield (1 , 5) (done exhausted)))))))
at-once = refl , refl , refl

-- The bound is exact here: three nodes to the first pair, and one for its answer.
at-once-bound : upstream 0 (pairs 3 [] zero-one five) + (0 * 1 + 1) ≡ 4
at-once-bound = refl

-- 2. The second pair is. Three more nodes: 1, 5 and its test. The test of the first pair was the fourth.
second : checks λ c → cost (call (testing only-one) c 3 [] zero-one five) ≡ 7
second = refl , refl , refl
second-bound : (upstream 1 (pairs 3 [] zero-one five) ≡ 5) × (upstream 1 (pairs 3 [] zero-one five) + (1 * 1 + 1) ≡ 7)
second-bound = refl , refl

-- 3. None is. The same work, and then the end is known. The bound allows one more, for an answer.
none : checks λ c → (now (call (testing no-pair) c 3 [] zero-one five) ≡ done exhausted) × (cost (call (testing no-pair) c 3 [] zero-one five) ≡ 7)
none = (refl , refl) , (refl , refl) , (refl , refl)
none-bound : (rejected (looking (testing no-pair)) (flat (over spots 3 [] (pair zero-one five))) ≡ 2) × (upstream 2 (pairs 3 [] zero-one five) + (2 * 1 + 1) ≡ 8)
none-bound = refl , refl

-- 4. A long way without a pair: 40 failures beside it. The first of them is visited, and then the key
-- is decided. So there are 40 choices, one failure, 0, 5 and the test.
behind-forty : checks λ c → cost (call (testing all-pairs) c 1 [] (past 40) five) ≡ 44
behind-forty = refl , refl , refl
no-pair-at-all : checks λ c → (now (call (testing all-pairs) c 1 [] (past 40) (fail {A = Nat})) ≡ done exhausted) × (cost (call (testing all-pairs) c 1 [] (past 40) (fail {A = Nat})) ≡ 43)
no-pair-at-all = (refl , refl) , (refl , refl) , (refl , refl)

-- 5. A client with a tree of its own: a choice, a failure and the answer for the first number 1, two
-- failures below a choice for 0.
own-tree : Nat × Nat → Tree Nat
own-tree (zero , y) = choice b fail fail
own-tree (_    , y) = choice b fail (ret y)

own-tree-small : Small 3 own-tree
own-tree-small (zero , y)  = tt
own-tree-small (suc x , y) = tt

own-work : checks λ c → cost (call own-tree c 3 [] zero-one five) ≡ 11
own-work = refl , refl , refl
own-work-bound : upstream 1 (pairs 3 [] zero-one five) + (1 * 3 + 3) ≡ 11
own-work-bound = refl

-- 6. Cuts. Without fuel the search looks at one node. With one unit it finds both pairs, and the client is cut.
no-fuel : checks λ c → call (testing all-pairs) c 0 [] zero-one five ≡ work (ready (done cut))
no-fuel = refl , refl , refl
client-cut : checks λ c → (now (call own-tree c 1 [] zero-one five) ≡ done cut) × (cost (call own-tree c 1 [] zero-one five) ≡ 7)
client-cut = (refl , refl) , (refl , refl) , (refl , refl)

------------------------------------------------------------------------
-- Wrong: bounds that leave a part out. Each is refuted by a call of the class.

Bound : Set
Bound = (k : Nat) → Road (Spot Nat Nat) → Nat

Holds : Bound → Set
Holds m = (test : Nat × Nat → Bool) (k n : Nat) (δ : Decisions) (t u : Tree Nat) → Few (looking (testing test)) k (flat (over spots n δ (pair t u)))
        → cost (call (testing test) no-check n δ t u) ≤ m k (pairs n δ t u)

-- With all three parts it holds. That is the theorem for tests.
all-three : Holds λ k r → upstream k r + (k * 1 + 1)
all-three test = small-bound (testing test) 1 (testing-small test) no-check

without-search : Holds (λ k r → k * 1 + 1) → ⊥
without-search h = h all-pairs 0 1 [] (past 40) five refl

without-refused : Holds (λ k r → upstream k r + 1) → ⊥
without-refused h = h only-one 1 3 [] zero-one five (inr refl)

without-answer : Holds (λ k r → upstream k r + k * 1) → ⊥
without-answer h = h all-pairs 0 3 [] zero-one five refl

-- The search up to the last refused pair isn't enough: the way to the accepted one counts.
before-that : Nat → Nat
before-that zero    = zero
before-that (suc k) = k
one-pair-less : Holds (λ k r → upstream (before-that k) r + (k * 1 + 1)) → ⊥
one-pair-less h = h only-one 1 3 [] zero-one five (inr refl)
