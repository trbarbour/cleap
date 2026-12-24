{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11G, part 3. The controls. The expected lists are written by hand. Each is
-- compared with three computations: the source meaning, with the labels that the named
-- translation reads off each derivation; the head of the scrutinee with a way through
-- the selected arm, if they are compatible; and the search of the generated program.
module CA11G.Cases where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Examples hiding (one)
open import Kics.Supplies using (sides)
open import Meaning.Demand using (Ty; nat; Val; Exp; ∅; ⊥ᵖ; zeroᵖ; sucᵖ; _yields_; _▸_)
open import Meaning.Answers using (results; results≅)
open import Link.Statement using (AgreesFor)
open import Link.Follow
open import Link.Read
open import Link.Translate using (Tr; Region; below; _∋_)
open import Link.Decided using (choices)
open import Link.Correct
open import Translated using (isZeroᵗ; sharedᵗ)
open import CA9C.Partial hiding (below)
open import CA9C.Observers using (all-answers)
open import CA9C.Cases using (reports; L; R; -)
open import CA10G.Sequence
open import CA10G.Cases using (through)
open import CA11G.Match
open import CA11G.Source
open import CA11G.Programs

------------------------------------------------------------------------
-- The three computations. A report is shown as what it says of two identities.

Row : Set
Row = Nat × (Maybe Bool × Maybe Bool)

-- The arm, 0 or 1, and then the answer with its labels.
Table : Set
Table = List (Nat × Row)

private
  which : Head → Nat
  which nothing  = 0
  which (just _) = 1

  see : ID → ID → Decisions → Maybe Bool × Maybe Bool
  see i j δ = decided i δ , decided j δ

  plain : Table → List Row
  plain rows = each rows λ { (_ , r) → one r }

  positions : (vs : List Nat) → List (Σ Nat λ v → v ∈ vs)
  positions []       = []
  positions (x ∷ xs) = (x , inl refl) ∷ each (positions xs) λ { (v , m) → one (v , inr m) }

-- Every source derivation, with the labels that the translation `t` reads off it.
source-rows : ID → ID → {e : Exp ∅ nat} {f : Envᴸ ∅ → Natᴸ} {A : Region} → Tr ∅ nat e f A → List Row
source-rows i j {e} t = each (positions (results e)) λ { (v , m) → one (v , see i j (choices t (to (results≅ e v) m))) }

three-ways : ID → ID → {e : Exp ∅ nat} (f : Supply → Natᴸ) {A : Region} → Tr ∅ nat e (λ _ → f []) A → Tree Head → (Head → Natᴸ) → Table → Set
three-ways i j f t m k rows = (source-rows i j t ≡ plain rows)
  × ((each (through (reports m) λ h → reports (observeNat (k h))) λ { ((h , v) , δ) → one (which h , v , see i j δ) }) ≡ rows)
  × ((each (reports (observeNat (f []))) λ { (v , δ) → one (v , see i j δ) }) ≡ plain rows)

------------------------------------------------------------------------
-- 1. A generated match whose arms search differently, on a coin that the arm reads
-- again. `x` is the coin's identity, and `c` that of the first arm's own choice.

x c : ID
x = left (left [])
c = left (right [])

xᴸ : Natᴸ
xᴸ = coinᴸ x

-- What the generator made: the one coin is handed over twice.
_ : selfArmsᴸ [] ≡ armsᴸ c xᴸ xᴸ
_ = refl

scrutinee-of-self : Tree Head
scrutinee-of-self = force xᴸ
arms-of-self : Head → Natᴸ
arms-of-self nothing  = choiceᴺ c (sucᴸ zeroᴸ) xᴸ
arms-of-self (just _) = xᴸ
after-self : Head → Tree Nat
after-self h = observeNat (arms-of-self h)

-- The arms are those that the translation of `arms` names, and the link is an instance of the general one.
private
  module M = Match (match-of (armsᵗ c))
_ : (h : Head) → M.arm ((tt , xᴸ) , xᴸ) h ≡ arms-of-self h
_ = λ { nothing → refl ; (just _) → refl }

self-link : observeNat (selfArmsᴸ []) ≡ (scrutinee-of-self >>=ᵀ after-self)
self-link = refl
self-link-general : observeNat (selfArmsᴸ []) ≡ (scrutinee-of-self >>=ᵀ λ h → observeNat (M.arm ((tt , xᴸ) , xᴸ) h))
self-link-general = M.link (observe-asks nat) ((tt , xᴸ) , xᴸ)

-- Two heads lead to the answer 1, once each. With `x` left there are the own choice's
-- two sides, and the second of them reads `x` again, which adds no choice.
self-three : three-ways x c selfArmsᴸ (selfArmsᵗ []) scrutinee-of-self arms-of-self
  ((0 , 1 , L , L) ∷ (0 , 0 , L , R) ∷ (1 , 1 , R , -) ∷ [])
self-three = refl , refl , refl

self-agrees : AgreesFor registered selfArms
self-agrees = closed-correct selfArmsᴸ (selfArmsᵗ [])

-- The labelled comparison, from the theorem.
module Self (v : Nat) = Closed selfArmsᴸ (selfArmsᵗ []) scrutinee-of-self after-self self-link v

self-in-two : (v : Nat) → selfArmsᴱ yields v ≅ Dependent [] scrutinee-of-self after-self v
self-in-two = Self.yields-in-two
self-least : (v : Nat) (d : selfArmsᴱ yields v) → let h , p , q , _ = to (self-in-two v) d in
  Least (final [] scrutinee-of-self p) (final [] (after-self h) q) (choices (selfArmsᵗ []) d)
self-least = Self.yields-labels

------------------------------------------------------------------------
-- 2. The repeated identifier needs the restart. The run that answers 0 decides `x`
-- in the scrutinee. In the arm, begun again from nothing, it decides `x` once more.

run-zero : Derivation [] (observeNat (selfArmsᴸ [])) 0
run-zero = inl (inr refl)

apart-zero : Dependent [] scrutinee-of-self after-self 0
apart-zero = to (Linked.sequenced [] scrutinee-of-self after-self self-link {0}) run-zero

_ : final [] scrutinee-of-self (fst (snd apart-zero)) ≡ (x , false) ∷ []
_ = refl
_ : final [] (after-self (fst apart-zero)) (fst (snd (snd apart-zero))) ≡ (x , false) ∷ (c , true) ∷ []
_ = refl

-- From what the scrutinee left, the first arm has two answers. From nothing it has a
-- third, where `x` goes right. Compatibility removes it.
arm-continued : answers (search 9 ((x , false) ∷ []) (after-self nothing)) ≡ 1 ∷ 0 ∷ []
arm-continued = refl
arm-alone : answers (search 9 [] (after-self nothing)) ≡ 1 ∷ 0 ∷ 1 ∷ []
arm-alone = refl

false-occurrence : Derivation [] scrutinee-of-self nothing × Derivation [] (after-self nothing) 1
false-occurrence = inl refl , inr (inr refl)
isn't-compatible : compatible? (final [] scrutinee-of-self (fst false-occurrence)) (final [] (after-self nothing) (snd false-occurrence)) ≡ false
isn't-compatible = refl

------------------------------------------------------------------------
-- 3. The match under its caller. The source derivation demands a part of each
-- variable, and `same-arm` says that it takes the arm that the program takes.

private
  xx : Envᴸ (∅ ▸ nat ▸ nat)
  xx = (tt , xᴸ) , xᴸ

  -- The coin's identity isn't one that the call may allocate.
  not-mine : (i : ID) → insideᴺ i xᴸ → below c ∋ i → ⊥
  not-mine i (inl e) b = sides (false ∷ []) (false ∷ []) [] i ([] , e) b
  not-mine i (inr (inl ())) b
  not-mine i (inr (inr ())) b

module Called (v : Nat) = MatchLabelled (armsᵗ c) [] xx (λ i _ → refl) (λ { i (inl (inl ())) ; i (inl (inr o)) → not-mine i o ; i (inr o) → not-mine i o }) v

-- The way to 1 by the first side asks the scrutinee for zero, and nothing of `a`.
one-way₁ : Called.Way 1
one-way₁ = from (Called.through-match 1) (nothing , inl refl , inl refl , tt)
_ : fst one-way₁ ≡ ((tt , ⊥ᵖ) , zeroᵖ)
_ = refl
-- The way to 0 asks both variables, which hold one coin.
zero-way : Called.Way 0
zero-way = from (Called.through-match 0) (nothing , inl refl , inr (inl refl) , tt)
_ : fst zero-way ≡ ((tt , zeroᵖ) , zeroᵖ)
_ = refl
-- After a successor, all that is behind it is asked through `a`, and nothing of it by the match.
other-one : Called.Way 1
other-one = from (Called.through-match 1) (just zeroᴸ , inr refl , inr refl , tt)
_ : fst other-one ≡ ((tt , sucᵖ zeroᵖ) , sucᵖ ⊥ᵖ)
_ = refl
_ : Meets (Called.ended 1 other-one) (just zeroᴸ) (sucᵖ ⊥ᵖ)
_ = Called.same-arm 1 other-one

------------------------------------------------------------------------
-- 4. An existing match, `shared`, on a computed number. Its arms draw different coins.

at-shared : ID
at-shared = left (left (right []))
first-coin : ID
first-coin = left (left [])

shared-arm : Head → Natᴸ
shared-arm = Match.arm (match-of (sharedᵗ (left []))) (tt , coinᴸ at-shared)
after-shared : Head → Tree Nat
after-shared h = observeNat (shared-arm h)

shared-link : observeNat (sharedOfCoinᴸ []) ≡ (force (coinᴸ at-shared) >>=ᵀ after-shared)
shared-link = Match.link (match-of (sharedᵗ (left []))) (observe-asks nat) (tt , coinᴸ at-shared)

shared-three : three-ways at-shared first-coin sharedOfCoinᴸ (sharedOfCoinᵗ []) (force (coinᴸ at-shared)) shared-arm
  ((0 , 0 , L , L) ∷ (0 , 1 , L , R) ∷ (1 , 0 , R , -) ∷ (1 , 2 , R , -) ∷ [])
shared-three = refl , refl , refl

module SharedCase (v : Nat) = Closed sharedOfCoinᴸ (sharedOfCoinᵗ []) (force (coinᴸ at-shared)) after-shared shared-link v
shared-in-two : (v : Nat) → sharedOfCoinᴱ yields v ≅ Dependent [] (force (coinᴸ at-shared)) after-shared v
shared-in-two = SharedCase.yields-in-two
shared-least : (v : Nat) (d : sharedOfCoinᴱ yields v) → let h , p , q , _ = to (shared-in-two v) d in
  Least (final [] (force (coinᴸ at-shared)) p) (final [] (after-shared h) q) (choices (sharedOfCoinᵗ []) d)
shared-least = SharedCase.yields-labels

------------------------------------------------------------------------
-- 5. Failing arms. The selected one loses the path, and the other is never looked at.

onlySuc-arm : Natᴸ → Head → Natᴸ
onlySuc-arm t = Match.arm (match-of (onlySucᵗ (left []))) (tt , t)

failing-three : three-ways at-shared [] failingArmᴸ (failingArmᵗ []) (force (coinᴸ at-shared)) (onlySuc-arm (coinᴸ at-shared)) ((1 , 2 , R , -) ∷ [])
failing-three = refl , refl , refl

under-suc : ID
under-suc = left (left (left (right [])))
unselected-three : three-ways under-suc [] unselectedᴸ (unselectedᵗ []) (force (sucᴸ (coinᴸ under-suc))) (onlySuc-arm (sucᴸ (coinᴸ under-suc))) ((1 , 2 , - , -) ∷ [])
unselected-three = refl , refl , refl
_ : observeNat (onlySuc-arm (sucᴸ (coinᴸ under-suc)) nothing) ≡ fail
_ = refl

-- No one tree stands for both arms, as CA9C's pair of two fixed sides would ask.
no-fixed-side : (u : Tree Nat) → ((h : Head) (v : Nat) → Derivation [] (observeNat (onlySuc-arm (coinᴸ at-shared) h)) v ≅ Derivation [] u v) → ⊥
no-fixed-side u f = from (f nothing 2) (to (f (just zeroᴸ) 2) refl)

------------------------------------------------------------------------
-- 6. Failing binders. `y` is bound to a failure in both programs, and both succeed.

unused-answers : (results unusedFailingᴱ ≡ 1 ∷ 0 ∷ 1 ∷ []) × (all-answers (observeNat (unusedFailingᴸ [])) ≡ 1 ∷ 0 ∷ 1 ∷ [])
unused-answers = refl , refl
half-answers : (results halfUsedᴱ ≡ 0 ∷ []) × (all-answers (observeNat (halfUsedᴸ [])) ≡ 0 ∷ [])
half-answers = refl , refl

unused-agrees : AgreesFor registered unusedFailing
unused-agrees = closed-correct unusedFailingᴸ (unusedFailingᵗ [])
half-agrees : AgreesFor registered halfUsed
half-agrees = closed-correct halfUsedᴸ (halfUsedᵗ [])

-- (a) To run what is bound first, even as far as its first constructor, is refuted by each of them.
StrictBinder : Set
StrictBinder = (bound result : Natᴸ) (v : Nat) → Derivation [] (observeNat result) v ≅ Derivation [] (force bound >>=ᵀ λ _ → observeNat result) v

not-strict : StrictBinder → ⊥
not-strict f = to (f failᴺ (halfUsedᴸ []) 0) (inl refl)
not-strict-unused : StrictBinder → ⊥
not-strict-unused f = to (f failᴺ (unusedFailingᴸ []) 1) (inl (inl refl))

------------------------------------------------------------------------
-- 7. The observer has to be `force`. With `observeNat` in its place a match would ask
-- for all of its scrutinee.

WholeScrutinee : Set
WholeScrutinee = (s : Supply) (t : Natᴸ) (v : Nat) → Derivation [] (observeNat (isZeroᴸ s t)) v ≅ Derivation [] (observeNat t >>=ᵀ λ { zero → ret 1 ; (suc _) → ret 0 }) v

-- That loses the answer of `isZero (suc failure)`, which is one of the library's examples,
not-whole : WholeScrutinee → ⊥
not-whole f = to (f (left []) (sucᴸ failᴺ) 0) refl
_ : observeNat (zeroTestᴸ []) ≡ (force (sucᴸ failᴺ) >>=ᵀ λ h → observeNat (Match.arm (match-of (isZeroᵗ (left []))) (tt , sucᴸ failᴺ) h))
_ = refl

-- and it answers `isZero (suc coin)` twice, which has one answer and reads no coin.
tail-three : three-ways under-suc [] tailCoinᴸ (tailCoinᵗ []) (force (sucᴸ (coinᴸ under-suc))) (Match.arm (match-of (isZeroᵗ (left []))) (tt , sucᴸ (coinᴸ under-suc))) ((1 , 0 , - , -) ∷ [])
tail-three = refl , refl , refl
whole-tail : all-answers (observeNat (sucᴸ (coinᴸ under-suc)) >>=ᵀ λ { zero → ret 1 ; (suc _) → ret 0 }) ≡ 0 ∷ 0 ∷ []
whole-tail = refl

-- An observer that asks for nothing isn't covered by the link, and can't be: it
-- succeeds on a match whose scrutinee fails.
asks-nothing : Asks nat (λ t → demand nat t ⊥ᵖ) → ⊥
asks-nothing a = subst (λ { (ret _) → ⊤ ; _ → ⊥ }) (Asks.at-fail a failᴺ refl) tt

------------------------------------------------------------------------
-- 8. The two sides cut a match in different places. `before (suc coin)` answers with
-- the coin. The source demands the coin as a part of the scrutinee. The program has
-- forced the constructor alone, reads the coin in the arm, and so finds it in the
-- second report. The union is the same.

before-arm : Head → Natᴸ
before-arm = Match.arm (match-of (beforeᵗ (left []))) (tt , sucᴸ (coinᴸ under-suc))

before-three : three-ways under-suc [] beforeCoinᴸ (beforeCoinᵗ []) (force (sucᴸ (coinᴸ under-suc))) before-arm ((1 , 0 , L , -) ∷ (1 , 1 , R , -) ∷ [])
before-three = refl , refl , refl

module Before (v : Nat) = MatchLabelled (beforeᵗ (left [])) [] (tt , sucᴸ (coinᴸ under-suc)) (λ i _ → refl)
  (λ { i (inl ()) ; i (inr (inl e)) b → sides [] (false ∷ false ∷ false ∷ []) [] i b ([] , e) ; i (inr (inr (inl ()))) ; i (inr (inr (inr ()))) }) v

before-way : Before.Way 1
before-way = from (Before.through-match 1) (just (coinᴸ under-suc) , refl , inr refl , tt)
demanded-in-all : Before.source-part 1 before-way ≡ sucᵖ (sucᵖ zeroᵖ)
demanded-in-all = refl
forced-by-match : final [] (force (sucᴸ (coinᴸ under-suc))) (fst (snd (to (Before.through-match 1) before-way))) ≡ []
forced-by-match = refl
read-in-arm : final [] (observeNat (before-arm (fst (to (Before.through-match 1) before-way)))) (fst (snd (snd (to (Before.through-match 1) before-way)))) ≡ (under-suc , true) ∷ []
read-in-arm = refl
