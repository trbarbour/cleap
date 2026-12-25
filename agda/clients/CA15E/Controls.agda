{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA15E, closed cases with expected results written by hand.
module CA15E.Controls where

open import Kics.Base
open import Kics.Bag using (sym; trans)
open import Kics.Runtime hiding (run)
open import CA13H.Language
open import CA13H.Store using (solve)
open import CA15E.Assignments
open import CA15E.Prune
open import CA15E.Sound
open import CA15E.Settled
open import CA15E.Source

-- Three unknowns, `x` the oldest, each with a key of its own
x y z : Var 3
x = inr (inr (inl tt))
y = inr (inl tt)
z = inl tt

key : Var 3 → ID
key (inl _)             = []
key (inr (inl _))       = false ∷ []
key (inr (inr (inl _))) = true ∷ []

go : (k m : Nat) → Program 3 Nat → Report 3 Nat
go = pruned 3 key

reference-of : Nat → Program 3 Nat → Outcome Nat
reference-of m p = search m [] (tree key p)

said : (k m : Nat) → Program 3 Nat → Told
said k m p = status-known 3 key k (go k m p)

skips : List (Skip 3 Nat) → List (Nat × Decisions)
skips []       = []
skips (u ∷ us) = (fuel u , decisions u) ∷ skips us

guess-all : Problem 3 → Program 3 Nat
guess-all cs = guess x (guess y (guess z (given cs (ret 7))))

------------------------------------------------------------------------
-- 1. An alias chain that contradicts itself. No two of its constraints do. The
-- reference draws all three and then tests. The pruned search looks at three constraints.

chain : Program 3 Nat
chain = guess-all (x ≐ y ∷ y ≐ z ∷ x ≢ z ∷ [])

chain-skipped : (found (go 9 3 chain) ≡ []) × (skips (skipped (go 9 3 chain)) ≡ (3 , []) ∷ [])
              × (visits (go 9 3 chain) ≡ 0) × (looked (go 9 3 chain) ≡ 3)
chain-skipped = refl , refl , refl , refl

chain-reference : (reference-of 3 chain ≡ outcome [] exhausted) × (nodes 3 [] (tree key chain) ≡ 43)
chain-reference = refl , refl

------------------------------------------------------------------------
-- 2. A satisfiable sibling that returns the same value twice keeps both occurrences.

siblings : Program 3 Nat
siblings = draw x (given (y ≢ y ∷ []) (ret 1)) (guess y (ret 7))

both-kept : (found (go 9 2 siblings) ≡ 7 ∷ 7 ∷ []) × (reference-of 2 siblings ≡ outcome (7 ∷ 7 ∷ []) exhausted)
          × (skips (skipped (go 9 2 siblings)) ≡ (1 , (true ∷ [] , false) ∷ []) ∷ [])
both-kept = refl , refl , refl

-- Nodes: 4 visited and 5 spared
sibling-work : (visits (go 9 2 siblings) ≡ 4) × (spared (skipped (go 9 2 siblings)) ≡ 5) × (nodes 2 [] (tree key siblings) ≡ 9)
sibling-work = refl , refl , refl

------------------------------------------------------------------------
-- 3. Repeated keys. A second draw of one unknown follows the first. And two unknowns may
-- share a key. The solver takes them for two, and finds the contradiction only when the
-- key is decided. It never claims one that isn't there.

again : Program 3 Nat
again = draw x (draw x (ret 1) (ret 2)) (draw x (ret 3) (ret 4))

followed-once : (found (go 9 1 again) ≡ 1 ∷ 4 ∷ []) × (reference-of 1 again ≡ outcome (1 ∷ 4 ∷ []) exhausted)
followed-once = refl , refl

one-key : Var 2 → ID
one-key _ = []

apart : Program 2 Nat
apart = given (inl tt ≢ inr (inl tt) ∷ []) (ret 7)

late : (walked (pruned 2 one-key 9 1 apart) ≡ exhausted) × (visits (pruned 2 one-key 9 1 apart) ≡ 1)
     × (search 1 [] (tree one-key apart) ≡ outcome [] exhausted)
late = refl , refl , refl

------------------------------------------------------------------------
-- 4. A check that stops. After two constraints both chains leave the same store, and the
-- third one decides. It is kept, and the next check starts with it.

loop : Program 3 Nat
loop = guess-all (x ≐ y ∷ y ≐ z ∷ x ≐ z ∷ [])

same-store : Σ (Known 3) λ s → (check 3 2 (nothing-known 3) (x ≐ y ∷ y ≐ z ∷ x ≢ z ∷ []) ≡ open-as (known (store s) (x ≢ z ∷ [])))
                             × (check 3 2 (nothing-known 3) (x ≐ y ∷ y ≐ z ∷ x ≐ z ∷ []) ≡ open-as (known (store s) (x ≐ z ∷ [])))
same-store = known (((tt , nothing) , just (false , just (inl tt))) , just (false , just (inl tt))) [] , refl , refl

-- One draw later the first is refuted on both sides, and the second has its answers.
stopped-chain : (found (go 2 3 chain) ≡ []) × (skips (skipped (go 2 3 chain)) ≡ (2 , (true ∷ [] , false) ∷ []) ∷ (2 , (true ∷ [] , true) ∷ []) ∷ [])
stopped-chain = refl , refl
stopped-loop : (found (go 2 3 loop) ≡ 7 ∷ 7 ∷ []) × (reference-of 3 loop ≡ outcome (7 ∷ 7 ∷ []) exhausted)
stopped-loop = refl , refl

-- Without any budget nothing is skipped.
no-budget : (skipped (go 0 3 chain) ≡ []) × (visits (go 0 3 chain) ≡ 43)
no-budget = refl , refl

------------------------------------------------------------------------
-- 5. A fresh draw, then an impossible guard. Without fuel the reference is cut. A failure
-- in its place would be exhausted. The report says that it doesn't know, and settled it
-- is cut.

impossible : Program 3 Nat
impossible = guess x (given (x ≢ x ∷ []) (ret 7))

at-zero : (reference-of 0 impossible ≡ outcome [] cut) × (reference-of 0 fail ≡ outcome [] exhausted)
at-zero = refl , refl

zero-report : (found (go 9 0 impossible) ≡ []) × (walked (go 9 0 impossible) ≡ exhausted) × (said 9 0 impossible ≡ not-known)
            × (finish 3 key 9 (go 9 0 impossible) ≡ outcome [] cut)
zero-report = refl , refl , refl , refl

-- The test counts all open unknowns of the context, and this program reads one. So with
-- one unit the status isn't known though it is exhausted. With three it is known.
with-more : (said 9 1 impossible ≡ not-known) × (reference-of 1 impossible ≡ outcome [] exhausted) × (said 9 3 impossible ≡ it-is exhausted)
with-more = refl , refl , refl

-- A cut in the walked part decides at once.
known-cut : said 9 1 siblings ≡ it-is cut
known-cut = refl

-- The search knows more than its reference: there is no answer at any fuel.
none-at-all : {v : Nat} → Derivation [] (tree key impossible) v → ⊥
none-at-all {v} d = from-empty (all-there 3 key 9 0 (hinted key impossible) (justified key impossible) tt {v}) d
  where
  open import Kics.Bag using (_≅_; from)
  from-empty : {B : Set} → ⊥ ≅ B → B → ⊥
  from-empty e b = from e b

------------------------------------------------------------------------
-- 6. A certificate of impossibility says nothing of the status. The same constraints are
-- refuted, at the same fuel and with the same decisions, before two trees that both
-- justify them. One is cut and the other isn't.

no-status : (guess-status : Nat → Decisions → Problem 3 → Status)
          → ((m : Nat) (cs : Problem 3) (h : Hinted 3 Nat) → Justified 3 key (under cs h) → solve 3 cs ≡ nothing
             → guess-status m [] cs ≡ status (search m [] (erase h)))
          → ⊥
no-status g right = differ (trans (sym (right 0 cs fail ((λ e v ()) , tt) refl)) (right 0 cs drawn justified-drawn refl))
  where
  cs = x ≢ x ∷ []
  drawn = body key impossible
  justified-drawn = justified key impossible
  differ : exhausted ≡ cut → ⊥
  differ ()

------------------------------------------------------------------------
-- 7. A test that the solver has no word for. `x` or `y` contradicts two bindings, which
-- isn't found. The reference path fails by itself.

or-test : Program 3 Nat
or-test = given (x is false ∷ y is false ∷ []) (other x y _||_ (ret 7))

unsupported : (found (go 9 3 or-test) ≡ []) × (visits (go 9 3 or-test) ≡ 5) × (reference-of 3 or-test ≡ outcome [] exhausted)
unsupported = refl , refl , refl
