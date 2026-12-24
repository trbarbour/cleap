{-# OPTIONS --safe --cubical-compatible #-}

-- The controls of step CA10G, section 3. The expected lists are written by hand. Each
-- is compared with three computations: the compatible pairs, the search of the
-- sequence that keeps the intermediate value, and the search of the sequence itself.
module CA10G.Cases where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Types
open import Link.Follow
open import Link.Read using (demand)
open import Meaning.Demand using (nat; wholeᴺ)
open import Orders using (i; j; left-coin)
open import CA9C.Partial
open import CA9C.Pairs using (both-of)
open import CA9C.Universal using (Occ)
open import CA9C.Observers using (all-answers)
open import CA9C.Cases using (reports; shown; L; R; -; coin-i; coin-j; two-zeros; maybe-left; maybe-right; k)
open import CA10G.Sequence
open import CA10G.Tagged

------------------------------------------------------------------------
-- What the comparison predicts: for each report of `t`, those of the tree that its
-- value selects, made from nothing, if they are compatible.

through : {A B : Set} → List (A × Decisions) → (A → List (B × Decisions)) → List ((A × B) × Decisions)
through xs f = each xs λ { (a , δ) → each (f a) λ { (b , ε) → when (compatible? δ ε) ((a , b) , merge δ ε) } }
  where
  when : {A : Set} → Bool → A → List A
  when true  x = one x
  when false x = []

Shown : Set → Set
Shown A = List (A × (Maybe Bool × Maybe Bool))

three-ways : {A B : Set} → Tree A → (A → Tree B) → Shown (A × B) → Set
three-ways t f expected = (shown (through (reports t) λ a → reports (f a)) ≡ expected)
                        × (shown (reports (keeping t f)) ≡ expected)
                        × (shown (reports (t >>=ᵀ f)) ≡ each expected λ { ((_ , b) , r) → one (b , r) })

------------------------------------------------------------------------
-- 1. The value selects the next computation: another coin after 0, none after 1.

select : Nat → Tree Nat
select zero    = coin-j
select (suc _) = ret 5

selected : three-ways coin-i select (((0 , 0) , L , L) ∷ ((0 , 1) , L , R) ∷ ((1 , 5) , R , -) ∷ [])
selected = refl , refl , refl

-- 2. Failure in one of the selected computations, and in the first.
only-one : Nat → Tree Nat
only-one zero    = fail
only-one (suc _) = ret 7

one-fails : three-ways coin-i only-one (((1 , 7) , R , -) ∷ [])
one-fails = refl , refl , refl

first-fails : three-ways (fail {Nat}) select []
first-fails = refl , refl , refl

-- 3. Decisions that one part leaves open. `maybe-left` reads `i` only when `j` went
-- right, and `after` reads `i` only after 0. Every way to be open or not occurs.
after : Nat → Tree Nat
after zero    = coin-i
after (suc _) = ret 5

open-parts : three-ways maybe-left after (((0 , 0) , L , L) ∷ ((0 , 1) , R , L) ∷ ((1 , 5) , L , R) ∷ [])
open-parts = refl , refl , refl

nothing-read : three-ways (ret 0) (λ _ → ret 5) (((0 , 5) , - , -) ∷ [])
nothing-read = refl , refl , refl

-- 4. The same key again. The second reading adds no choice: the coin gives two and
-- not four.
again-i : three-ways coin-i (λ a → mapᵀ (a +_) coin-i) (((0 , 0) , L , -) ∷ ((1 , 2) , R , -) ∷ [])
again-i = refl , refl , refl

-- 5. A conflict that the value makes: after 0 the coin should show 1, after 1 it
-- should show 0. Each part has answers on its own.
other-side : Nat → Tree ⊤
other-side zero    = demand nat left-coin (wholeᴺ 1)
other-side (suc _) = demand nat left-coin (wholeᴺ 0)

conflict : three-ways coin-i other-side []
conflict = refl , refl , refl
_ : (shown (reports (other-side 0)) ≡ (tt , R , -) ∷ []) × (shown (reports (other-side 1)) ≡ (tt , L , -) ∷ [])
_ = refl , refl

-- 6. The value is ignored. All occurrences stay: two values that lead to one answer,
-- one value reached twice, and that with a second part that also has its answer twice.
two-fives : Tree Nat
two-fives = choice j (ret 5) (ret 5)

two-values : three-ways coin-i (λ _ → ret 5) (((0 , 5) , L , -) ∷ ((1 , 5) , R , -) ∷ [])
two-values = refl , refl , refl

one-value-twice : three-ways two-zeros (λ _ → ret 5) (((0 , 5) , L , -) ∷ ((0 , 5) , R , -) ∷ [])
one-value-twice = refl , refl , refl

twice-twice : three-ways two-zeros (λ _ → two-fives) (((0 , 5) , L , L) ∷ ((0 , 5) , L , R) ∷ ((0 , 5) , R , L) ∷ ((0 , 5) , R , R) ∷ [])
twice-twice = refl , refl , refl

------------------------------------------------------------------------
-- 7. CA9C's examples: its pair of two trees is the sequence that keeps the value,
-- with a constant second part.

special : {A B : Set} (t : Tree A) (u : Tree B) → both-of t u ≡ keeping t λ _ → u
special t u = refl

-- One shared choice: read on both sides, on one, on neither, and opposite. 2, 2, 1, 0.
both-read : three-ways coin-i (λ _ → coin-i) (((0 , 0) , L , -) ∷ ((1 , 1) , R , -) ∷ [])
both-read = refl , refl , refl
one-reads : three-ways coin-i (λ _ → ret tt) (((0 , tt) , L , -) ∷ ((1 , tt) , R , -) ∷ [])
one-reads = refl , refl , refl
none-reads : three-ways (ret tt) (λ _ → ret tt) (((tt , tt) , - , -) ∷ [])
none-reads = refl , refl , refl
opposite : three-ways (demand nat left-coin (wholeᴺ 0)) (λ _ → demand nat left-coin (wholeᴺ 1)) []
opposite = refl , refl , refl

-- The three compatible pairs.
three : three-ways maybe-left (λ _ → maybe-right) (((0 , 0) , - , L) ∷ ((0 , 1) , R , L) ∷ ((1 , 0) , L , R) ∷ [])
three = refl , refl , refl

------------------------------------------------------------------------
-- 8. What is removed from the second part. The first part of this run decided `j`
-- right and `i` left, and handed both on. The second reads only `i`. From the shared
-- start it makes that decision itself, and `j` isn't in its report.

both-decided : Tree Nat
both-decided = choice j fail (choice i (ret 0) fail)

run-of : Derivation [] (both-decided >>=ᵀ after) 0
run-of = inr (inl refl)

cut-there : Threaded [] both-decided after 0
cut-there = to (then≅ [] both-decided after) run-of
apart : Dependent [] both-decided after 0
apart = to (dependent≅ [] both-decided after) run-of

handed-on : final (final [] both-decided (fst (snd cut-there))) (after 0) (snd (snd cut-there)) ≡ (i , false) ∷ (j , true) ∷ []
handed-on = refl
on-its-own : final [] (after 0) (fst (snd (snd apart))) ≡ (i , false) ∷ []
on-its-own = refl
round-again : from (dependent≅ [] both-decided after) apart ≡ run-of
round-again = refl

-- To begin again elsewhere, the new start must be part of the old. From a state that
-- has `i` left there is no 1, though there is one from the empty state.
start-matters : ((δ θ : Decisions) → Derivation θ coin-i 1 ≅ Apart-from δ θ coin-i 1) → ⊥
start-matters f = suc≢zero (sym (fst (to (f ((i , false) ∷ []) []) (inr refl))))
  where
  suc≢zero : {n : Nat} → suc n ≡ zero → ⊥
  suc≢zero e = subst (λ { zero → ⊥ ; (suc _) → ⊤ }) e tt

------------------------------------------------------------------------
-- 9. Wrong simplifications, each with the occurrence that shows it

-- (a) Leave out compatibility, since both parts already succeed on their own.
Uncoupled : {A B : Set} → Tree A → (A → Tree B) → B → Set
Uncoupled {A} t f z = Σ A λ a → Derivation [] t a × Derivation [] (f a) z

-- The coin shows 0, and then the same coin shows 1.
false-occurrence : Uncoupled coin-i other-side tt
false-occurrence = 0 , inl refl , inr refl
isn't-compatible : compatible? (final [] coin-i (fst (snd false-occurrence))) (final [] (other-side 0) (snd (snd false-occurrence))) ≡ false
isn't-compatible = refl

not-uncoupled : ({A B : Set} (t : Tree A) (f : A → Tree B) (z : B) → Derivation [] (t >>=ᵀ f) z ≅ Uncoupled t f z) → ⊥
not-uncoupled g = from (snd (runAll (coin-i >>=ᵀ other-side))) (from (g coin-i other-side tt) false-occurrence)

-- (b) Leave out the first part when the second ignores its value.
not-ignored : ({A B : Set} (t : Tree A) (u : Tree B) (z : B) → Occ t → Derivation [] (t >>=ᵀ λ _ → u) z ≅ Derivation [] u z) → ⊥
not-ignored g = apart-sides (trans (sym (from-to f (inl refl))) (trans (cong (from f) (unique _≟_ _ _)) (from-to f (inr refl))))
  where
  f : Derivation [] (two-zeros >>=ᵀ λ _ → ret 5) 5 ≅ (5 ≡ 5)
  f = g two-zeros (ret 5) 5 (0 , inl refl)
  apart-sides : inl {A = 5 ≡ 5} {B = 5 ≡ 5} refl ≡ inr refl → ⊥
  apart-sides e = subst (λ { (inl _) → ⊤ ; (inr _) → ⊥ }) e tt

-- (c) Compare one key. For the pair of a coin with itself a key would do. In general
-- none exists, even when the key of the second part may depend on the intermediate
-- value: here that value is 0 in both occurrences of the first part.
same-zero : Tree Nat
same-zero = choice j (ret 0) (choice i (ret 0) fail)

next : Nat → Tree Nat
next _ = maybe-right

three-again : three-ways same-zero next (((0 , 0) , - , L) ∷ ((0 , 1) , R , L) ∷ ((0 , 0) , L , R) ∷ [])
three-again = refl , refl , refl

no-key : {D : Set} (f : Occ same-zero → D) (g : (a : Nat) → Occ (next a) → D)
  → ((x : Occ same-zero) (y : Occ (next (fst x))) → Compatible (final [] same-zero (snd x)) (final [] (next (fst x)) (snd y)) → f x ≡ g (fst x) y)
  → ((x : Occ same-zero) (y : Occ (next (fst x))) → f x ≡ g (fst x) y → Compatible (final [] same-zero (snd x)) (final [] (next (fst x)) (snd y))) → ⊥
no-key f g there back = back went-left went-right
  (trans (there went-left open-right tt) (trans (sym (there open-left open-right tt)) (there open-left went-right tt)))
  where
  open-left went-left : Occ same-zero
  open-left = 0 , inl refl
  went-left = 0 , inr (inl refl)
  open-right went-right : Occ maybe-right
  open-right = 0 , inl refl
  went-right = 1 , inr (inr refl)
