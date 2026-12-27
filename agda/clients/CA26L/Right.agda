{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26L, the results: what the three generated queries return, for every target, both
-- bounds and every fuel, and which pairs their source terms have as values.
module CA26L.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst; to; from)
open import Kics.Runtime hiding (sound)
open import Meaning.Demand using (_yields_; nat; _⊗_)
open import Search.Certificate using (source; complete)
open import CA10F.Closed using (walk; single)
open import CA11H.Closed using (only-if)
open import CA13D.Arithmetic
open import CA13D.Draws using (draw; matching; Ordered; ended)
open import CA24G.Price using (price; price-small)
open import CA24G.Runs using (sift; within; backwards)
open import CA26L.Query
open import CA26L.Closed using (closed; guard-decides)
open import CA26L.Model

-- x coins worth 2 and y worth 3 make t.
Pays : (t b c : Nat) → Nat × Nat → Set
Pays t b c (x , y) = (x ≤ b) × (y ≤ c) × (2 * x + 3 * y ≡ t)

-- All of them, with the most x first
payments : (t b c : Nat) → List (Nat × Nat)
payments t b c = rows 1 2 t b c

------------------------------------------------------------------------
-- From the searches to the model

private
  mapping : (Nat × Nat → Nat × Nat) → Outcome (Nat × Nat) → Outcome (Nat × Nat)
  mapping f (outcome vs s) = outcome (mapped f vs) s

  mapped-++ : (f : Nat × Nat → Nat × Nat) (vs ws : List (Nat × Nat)) → mapped f (vs ++ ws) ≡ mapped f vs ++ mapped f ws
  mapped-++ f []       ws = refl
  mapped-++ f (v ∷ vs) ws = cong (f v ∷_) (mapped-++ f vs ws)

  mapping-join : (f : Nat × Nat → Nat × Nat) (o r : Outcome (Nat × Nat)) → mapping f (join o r) ≡ join (mapping f o) (mapping f r)
  mapping-join f (outcome vs exhausted) (outcome ws s) = cong (λ us → outcome us s) (mapped-++ f vs ws)
  mapping-join f (outcome vs cut)       (outcome ws s) = cong (λ us → outcome us cut) (mapped-++ f vs ws)

  -- CA10F's walk is CA13D's draw, and what is made of an answer can wait to the end.
  through : (f : Nat × Nat → Nat × Nat) (g m : Nat) (K L : Nat → Nat → Outcome (Nat × Nat)) → ((x h : Nat) → K x h ≡ mapping f (L x h)) → walk g m K ≡ mapping f (draw g m L)
  through f g       zero    K L h = h zero g
  through f zero    (suc m) K L h = refl
  through f (suc g) (suc m) K L h = trans (trans (cong (λ o → join o (walk g m K)) (h (suc m) g)) (cong (join (mapping f (L (suc m) g))) (through f g m K L h)))
    (sym (mapping-join f (L (suc m) g) (draw g m L)))

  in-test : (f : Nat × Nat → Nat × Nat) (t n : Nat) (v : Nat × Nat) → only-if t n (single (f v)) ≡ mapping f (matching t n v)
  in-test f zero    zero    v = refl
  in-test f zero    (suc n) v = refl
  in-test f (suc t) zero    v = refl
  in-test f (suc t) (suc n) v = in-test f t n v

  unmapped : (vs : List (Nat × Nat)) → mapped (λ v → v) vs ≡ vs
  unmapped []       = refl
  unmapped (v ∷ vs) = cong (v ∷_) (unmapped vs)

small-model : (t b c fuel : Nat) → result small-first t b c fuel ≡ request 1 2 t b c fuel
small-model t b c fuel = trans (closed small-first t b c fuel)
  (trans (through (λ v → v) fuel b _ _ λ x f → through (λ v → v) f c _ _ λ y _ → in-test (λ v → v) t (amount 1 2 x y) (x , y)) (as-it-is (request 1 2 t b c fuel)))
  where
  as-it-is : (o : Outcome (Nat × Nat)) → mapping (λ v → v) o ≡ o
  as-it-is (outcome vs s) = cong (λ us → outcome us s) (unmapped vs)

private
  large-model : (t b c fuel : Nat) → result large-first t b c fuel ≡ mapping swap (request 2 1 t c b fuel)
  large-model t b c fuel = trans (closed large-first t b c fuel)
    (through swap fuel c _ _ λ y f → through swap f b _ _ λ x _ → in-test swap t (amount 2 1 y x) (y , x))

  answers-of : (f : Nat × Nat → Nat × Nat) (o : Outcome (Nat × Nat)) → answers (mapping f o) ≡ mapped f (answers o)
  answers-of f (outcome vs s) = refl

  status-of : (f : Nat × Nat → Nat × Nat) (o : Outcome (Nat × Nat)) → status (mapping f o) ≡ status o
  status-of f (outcome vs s) = refl

  twice-swapped : (vs : List (Nat × Nat)) → mapped swap (mapped swap vs) ≡ vs
  twice-swapped []       = refl
  twice-swapped (v ∷ vs) = cong (v ∷_) (twice-swapped vs)

------------------------------------------------------------------------
-- `offer`

payments-to : (t b c : Nat) (v : Nat × Nat) → v ∈ payments t b c → Pays t b c v
payments-to t b c = rows-to 1 2 t c b

payments-from : (t b c : Nat) (v : Nat × Nat) → Pays t b c v → v ∈ payments t b c
payments-from t b c = rows-from 1 2 t c b

payments-ordered : (t b c : Nat) → Ordered (payments t b c)
payments-ordered = rows-ordered 1 2

-- The solutions that the fuel pays for, in this order, each once
answers-are : (t b c fuel : Nat) → answers (result small-first t b c fuel) ≡ sift (within (price b c) fuel) (payments t b c)
answers-are t b c fuel = trans (cong answers (small-model t b c fuel)) (request-rows 1 2 t b c fuel)

status-is : (t b c fuel : Nat) → status (result small-first t b c fuel) ≡ ended ((b + c) ≤ᵇ fuel)
status-is t b c fuel = trans (cong status (small-model t b c fuel)) (request-status 1 2 t b c fuel)

offer-is : (t b c fuel : Nat) → result small-first t b c fuel ≡ outcome (sift (within (price b c) fuel) (payments t b c)) (ended ((b + c) ≤ᵇ fuel))
offer-is t b c fuel = whole _ (answers-are t b c fuel) (status-is t b c fuel)
  where
  whole : (o : Outcome (Nat × Nat)) {vs : List (Nat × Nat)} {s : Status} → answers o ≡ vs → status o ≡ s → o ≡ outcome vs s
  whole (outcome _ _) refl refl = refl

member-to : (t b c fuel : Nat) (v : Nat × Nat) → v ∈ answers (result small-first t b c fuel) → Pays t b c v × (price b c v ≤ fuel)
member-to t b c fuel v i = request-to 1 2 t b c fuel v (subst (λ o → v ∈ answers o) (small-model t b c fuel) i)

member-from : (t b c fuel : Nat) (v : Nat × Nat) → Pays t b c v → price b c v ≤ fuel → v ∈ answers (result small-first t b c fuel)
member-from t b c fuel v s p = subst (λ o → v ∈ answers o) (sym (small-model t b c fuel)) (request-from 1 2 t b c fuel v s p)

------------------------------------------------------------------------
-- The draws in the other order, by the guard: at EVERY fuel the same answers, reversed,
-- and the same status. If only the bindings are exchanged, nothing changes.

turned-answers : (t b c fuel : Nat) → answers (result large-first t b c fuel) ≡ backwards (answers (result small-first t b c fuel))
turned-answers t b c fuel = trans (cong answers (large-model t b c fuel)) (trans (answers-of swap (request 2 1 t c b fuel))
  (trans (cong (mapped swap) (request-turned 1 2 t b c fuel)) (trans (twice-swapped _) (cong (λ o → backwards (answers o)) (sym (small-model t b c fuel))))))

turned-status : (t b c fuel : Nat) → status (result large-first t b c fuel) ≡ status (result small-first t b c fuel)
turned-status t b c fuel = trans (cong status (large-model t b c fuel)) (trans (status-of swap (request 2 1 t c b fuel))
  (trans (request-status 2 1 t c b fuel) (trans (cong (λ n → ended (n ≤ᵇ fuel)) (+-comm c b)) (sym (status-is t b c fuel)))))

bindings-same : (t b c fuel : Nat) → result bindings-only t b c fuel ≡ result small-first t b c fuel
bindings-same = guard-decides

------------------------------------------------------------------------
-- The values of the source term, which was generated from the declaration

private
  covering : (t b c : Nat) → Exhausted (status (result small-first t b c (b + c)))
  covering t b c = subst Exhausted (sym (trans (status-is t b c (b + c)) (cong ended (test-true (b + c) (b + c) (≤-refl (b + c)))))) tt

source-to : (t b c : Nat) (v : Nat × Nat) → _yields_ {nat ⊗ nat} (source-of small-first t b c) v → Pays t b c v
source-to t b c v y = fst (member-to t b c (b + c) v (from (complete (certified small-first t b c (b + c)) (covering t b c)) y))

source-from : (t b c : Nat) (v : Nat × Nat) → Pays t b c v → _yields_ {nat ⊗ nat} (source-of small-first t b c) v
source-from t b c (x , y) s = source (certified small-first t b c (b + c)) (member-from t b c (b + c) (x , y) s (price-small b c x y (fst s) (fst (snd s))))
