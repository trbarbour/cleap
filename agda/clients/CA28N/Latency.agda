{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28N, why nothing prepared doesn't mean nothing to wait for, and why the bound has three
-- parts. In each family CA25O's client prepares nothing before the first answer, two of the parts
-- are fixed, and the work grows with the third.
module CA28N.Latency where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime
open import CA13I.Replay using (Trace ; trace)
open import CA20L.Product using (pair)
open import CA23R.Routes using (over ; flat ; going-on)
open import CA25O.Client using (module Delayed ; nothing-before)
open import CA25O.Delay using (always ; Quiet)
open import CA28N.Later
open import CA28N.Bound
open import CA28N.Client
open import CA28N.First

-- What CA25O says of a call, and its work before the first answer
Nothing-prepared : {A B C : Set} → (A × B → Tree C) → Nat → Decisions → Tree A → Tree B → Set
Nothing-prepared more n δ t u = Quiet (Delayed.noted (going-on more) always (λ _ → true) n δ t u u)

wait-for : {A B C : Set} → (A × B → Tree C) → Nat → Decisions → Tree A → Tree B → Nat
wait-for more n δ t u = cost (Measured.delaying (going-on more) (looking more) (λ _ → true) n δ t u u)

Accepted-after : {A B C : Set} → Nat → (A × B → Tree C) → Nat → Decisions → Tree A → Tree B → Set
Accepted-after k more n δ t u = Few (looking more) k (flat (over spots n δ (pair t u)))

private
  waits-asks : {A B C : Set} (more : A × B → Tree C) (n : Nat) (δ : Decisions) (t : Tree A) (u : Tree B) → wait-for more n δ t u ≡ asked (looking more) (pairs n δ t u)
  waits-asks more n δ t u = delay (going-on more) (looking more) (λ _ → true) n δ t u u

  quiet : {A B C : Set} (more : A × B → Tree C) (n : Nat) (δ : Decisions) (t : Tree A) (u : Tree B) → Nothing-prepared more n δ t u
  quiet more n δ t u = nothing-before (going-on more) (λ _ → true) n δ t u u

  weaker : (m n : Nat) → suc m ≤ n → m ≤ n
  weaker zero    n       p = tt
  weaker (suc m) (suc n) p = weaker m n p

-- A way with b failures beside it. The key is decided, so not even fuel is used.
a : ID
a = false ∷ []
decided-a : Decisions
decided-a = (a , true) ∷ []

past : Nat → Tree Nat
past zero    = ret 0
past (suc b) = choice a fail (past b)

is-zero : Nat → Bool
is-zero zero    = true
is-zero (suc n) = false

first-zero : Nat × Nat → Bool
first-zero x = is-zero (fst x)

------------------------------------------------------------------------
-- 1. The search for the first pair. That pair is accepted, by a test.

late-search : (b : Nat) → Nothing-prepared (testing first-zero) 0 decided-a (past b) (ret 0)
            × (Accepted-after 0 (testing first-zero) 0 decided-a (past b) (ret 0)
            × (b ≤ wait-for (testing first-zero) 0 decided-a (past b) (ret 0)))
late-search b = quiet (testing first-zero) 0 decided-a (past b) (ret 0) , accepted b , subst (b ≤_) (sym (waits-asks (testing first-zero) 0 decided-a (past b) (ret 0))) (long b)
  where
  accepted : (b : Nat) → Accepted-after 0 (testing first-zero) 0 decided-a (past b) (ret 0)
  accepted zero    = refl
  accepted (suc b) = accepted b
  long : (b : Nat) → b ≤ asked (looking (testing first-zero)) (pairs 0 decided-a (past b) (ret 0))
  long zero    = tt
  long (suc b) = long b

------------------------------------------------------------------------
-- 2. The price of one pair. There is only one, found after two nodes, and it is accepted.

late-client : (b : Nat) → Nothing-prepared {Nat} {Nat} (λ _ → past b) 0 decided-a (ret 0) (ret 0)
            × (Accepted-after {Nat} {Nat} 0 (λ _ → past b) 0 decided-a (ret 0) (ret 0)
            × ((upstream 0 (pairs 0 decided-a (ret 0) (ret 0)) ≡ 2)
            × (b ≤ wait-for {Nat} {Nat} (λ _ → past b) 0 decided-a (ret 0) (ret 0))))
late-client b = quiet (λ _ → past b) 0 decided-a (ret 0) (ret 0) , accepted b , refl , subst (b ≤_) (sym (waits-asks (λ _ → past b) 0 decided-a (ret 0) (ret 0))) (long b)
  where
  accepted : (b : Nat) → Accepted-after {Nat} {Nat} 0 (λ _ → past b) 0 decided-a (ret 0) (ret 0)
  accepted zero    = refl
  accepted (suc b) = accepted b
  long : (b : Nat) → b ≤ asked (looking (λ _ → past b)) (pairs {Nat} {Nat} 0 decided-a (ret 0) (ret 0))
  long zero    = tt
  long (suc b) = long b

------------------------------------------------------------------------
-- 3. The number of refused pairs. A test takes one node, and the first pair is found after three.

name : Nat → ID
name zero    = true ∷ []
name (suc j) = false ∷ name j

many : Nat → Tree Nat
many zero    = ret 0
many (suc b) = choice (name b) (ret 1) (many b)

private
  -- All decisions so far are on names from j on.
  From : Nat → Decisions → Set
  From j []            = ⊤
  From j ((i , d) ∷ δ) = (Σ Nat λ k → i ≡ name (k + j)) × From j δ

  +-suc : (m n : Nat) → m + suc n ≡ suc (m + n)
  +-suc zero    n = refl
  +-suc (suc m) n = cong suc (+-suc m n)

  not-same : (j k : Nat) → sameID (name j) (name (k + suc j)) ≡ false
  not-same j k = subst (λ m → sameID (name j) (name m) ≡ false) (sym (+-suc k j)) (differ j k)
    where
    differ : (j k : Nat) → sameID (name j) (name (suc (k + j))) ≡ false
    differ zero    k = refl
    differ (suc j) k = subst (λ m → sameID (name j) (name m) ≡ false) (sym (+-suc k j)) (differ j k)

  still-open : (j : Nat) (δ : Decisions) → From (suc j) δ → decided (name j) δ ≡ nothing
  still-open j []            f             = refl
  still-open j ((i , d) ∷ δ) ((k , e) , f) with sameID (name j) i | trans (cong (sameID (name j)) e) (not-same j k)
  ... | false | _  = still-open j δ f
  ... | true  | ()

  one-lower : (j : Nat) (δ : Decisions) → From (suc j) δ → From j δ
  one-lower j []            f             = tt
  one-lower j ((i , d) ∷ δ) ((k , e) , f) = (suc k , trans e (cong name (+-suc k j))) , one-lower j δ f

late-count : (b : Nat) → Nothing-prepared (testing first-zero) (suc b) [] (many (suc b)) (ret 0)
           × ((upstream 0 (pairs (suc b) [] (many (suc b)) (ret 0)) ≡ 3)
           × (b ≤ wait-for (testing first-zero) (suc b) [] (many (suc b)) (ret 0)))
late-count b = quiet (testing first-zero) (suc b) [] (many (suc b)) (ret 0) , refl ,
  subst (b ≤_) (sym (waits-asks (testing first-zero) (suc b) [] (many (suc b)) (ret 0)))
    (weaker b (asked g (pairs (suc b) [] (many (suc b)) (ret 0))) (long (suc b) [] [] tt exhausted exhausted))
  where
  g = looking (testing first-zero)
  keep : Keep Nat (Trace Nat)
  keep n own a = trace a own n
  long : (b : Nat) (own ε : Decisions) → From b ε → (p q : Status) → b ≤ asked g (flatten (below [] (ret 0)) (road keep b own ε (many b) p end) q)
  long zero    own ε f p q = tt
  long (suc b) own ε f p q = subst (λ d → suc b ≤ suc (asked g (flatten (below [] (ret 0)) (roadC keep d (suc b) own ε (name b) (ret 1) (many b) p end) q)))
    (sym (still-open b ε f)) (≤-suc b _ (≤-suc b _ (≤-suc b _ (long b ((name b , true) ∷ own) ((name b , true) ∷ ε) ((zero , refl) , one-lower b ε f) p (both q exhausted)))))

------------------------------------------------------------------------
-- So no number bounds the work of all calls that prepare nothing, not even with tests alone.

Quiet-is-quick : Set
Quiet-is-quick = Σ Nat λ m → (n : Nat) (δ : Decisions) (t u : Tree Nat) → Nothing-prepared (testing first-zero) n δ t u → wait-for (testing first-zero) n δ t u ≤ m

quiet-not-quick : Quiet-is-quick → ⊥
quiet-not-quick (m , b) = too-many m (then-≤ (suc m) (wait-for (testing first-zero) 0 decided-a (past (suc m)) (ret 0)) m (snd (snd (late-search (suc m)))) (b 0 decided-a (past (suc m)) (ret 0) (fst (late-search (suc m)))))
  where
  too-many : (m : Nat) → suc m ≤ m → ⊥
  too-many (suc m) p = too-many m p
