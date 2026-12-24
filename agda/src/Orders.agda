{-# OPTIONS --safe --cubical-compatible #-}

-- Two demands in either order, and clients that depend on a recorded choice. This is
-- the route by hand of step CA5. It stays in the core, so it is also compiled and
-- run. Univalence.ByLibrary and Univalence.ByTransport do the same with two other
-- tools.
module Orders where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Types
open import Link.States
open import Link.Along
open import Link.Follow
open import Link.Read
open import Link.Statement using (flip≅)
open import Meaning.Demand using (nat; wholeᴺ)
open import Kics.Examples using (coinᴸ)

------------------------------------------------------------------------
-- The two orders of two demands, on independent coins

i j : ID
i = ident (left [])
j = ident (right [])

left-coin right-coin : Natᴸ
left-coin  = coinᴸ (left [])
right-coin = coinᴸ (right [])

left-first right-first : Tree ⊤
left-first  = demand nat left-coin (wholeᴺ 0) >>=ᵀ λ _ → demand nat right-coin (wholeᴺ 1)
right-first = demand nat right-coin (wholeᴺ 1) >>=ᵀ λ _ → demand nat left-coin (wholeᴺ 0)

one-order : Derivation [] left-first tt
one-order = inl (inr refl)
other-order : Derivation [] right-first tt
other-order = inr (inl refl)

-- The final lists hold the decisions as they were made, the latest first.
one-list : final [] left-first one-order ≡ (j , true) ∷ (i , false) ∷ []
one-list = refl
other-list : final [] right-first other-order ≡ (i , false) ∷ (j , true) ∷ []
other-list = refl

lists-differ : final [] left-first one-order ≡ final [] right-first other-order → ⊥
lists-differ e = false≢true (sym (cong latest e))
  where
  latest : Decisions → Bool
  latest []            = false
  latest ((_ , b) ∷ _) = b

-- And every lookup agrees, here and for any two values, parts and states.
lookups-agree : final [] left-first one-order ≈ final [] right-first other-order
lookups-agree = snd (any-order nat nat left-coin right-coin (wholeᴺ 0) (wholeᴺ 1) []) one-order

------------------------------------------------------------------------
-- What the clients look at. It is defined for one tree alone, from the state that
-- its own derivation ends in, and mentions no correspondence.

WentLeft : {A : Set} (δ : Decisions) (t : Tree A) {v : A} → ID → Derivation δ t v → Set
WentLeft δ t k d = decided k (final δ t d) ≡ just false

-- Client 1: the derivations in which the choice `k` went left.
Located : (D : Set) → (D → Set) → Set
Located = Σ

-- Client 2: a test for that, with its two laws.
record Test (D : Set) (F : D → Set) : Set where
  constructor test
  field
    decide   : D → Bool
    true-means : (d : D) → decide d ≡ true → F d
    means-true : (d : D) → F d → decide d ≡ true
open Test public

leftTest : {A : Set} (δ : Decisions) (t : Tree A) {v : A} (k : ID) → Test (Derivation δ t v) (WentLeft δ t k)
leftTest δ t k = test (λ d → isLeft (decided k (final δ t d))) (λ d → sound′ (decided k (final δ t d))) (λ d → complete′ (decided k (final δ t d)))
  where
  isLeft : Maybe Bool → Bool
  isLeft (just false) = true
  isLeft (just true)  = false
  isLeft nothing      = false
  sound′ : (m : Maybe Bool) → isLeft m ≡ true → m ≡ just false
  sound′ (just false) e = refl
  sound′ (just true)  ()
  sound′ nothing      ()
  complete′ : (m : Maybe Bool) → m ≡ just false → isLeft m ≡ true
  complete′ m e = subst (λ m → isLeft m ≡ true) (sym e) refl

------------------------------------------------------------------------
-- Both clients moved along a correspondence that preserves lookups. The two
-- families are independent, and `same-left` is what connects them.

module ByHand {A B : Set} (δ : Decisions) (t : Tree A) {v : A} (u : Tree B) {w : B} (c : Corresponds δ t v u w) (k : ID) where

  same-left : (d : Derivation δ t v) → WentLeft δ t k d ≅ WentLeft δ u k (to (fst c) d)
  same-left d = equal-to (snd c d k)
    where
    equal-to : {a b x : Maybe Bool} → a ≡ b → (a ≡ x) ≅ (b ≡ x)
    equal-to refl = id≅

  located : Located (Derivation δ t v) (WentLeft δ t k) ≅ Located (Derivation δ u w) (WentLeft δ u k)
  located = Σ≅ same-left ∘≅ along (flip≅ (fst c)) (WentLeft δ u k)

  tested : Test (Derivation δ t v) (WentLeft δ t k) → Test (Derivation δ u w) (WentLeft δ u k)
  tested x = test (λ d → decide x (back d))
    (λ d e → subst (WentLeft δ u k) (to-from (fst c) d) (to (same-left (back d)) (true-means x (back d) e)))
    (λ d l → means-true x (back d) (from (same-left (back d)) (subst (WentLeft δ u k) (sym (to-from (fst c) d)) l)))
    where
    back : Derivation δ u w → Derivation δ t v
    back = from (fst c)

------------------------------------------------------------------------
-- The clients on the two orders of two coins

two-orders : Corresponds [] left-first tt right-first tt
two-orders = any-order nat nat left-coin right-coin (wholeᴺ 0) (wholeᴺ 1) []

open ByHand [] left-first right-first two-orders

i-left : WentLeft [] left-first i one-order
i-left = refl

-- By hand everything reduces to the other derivation, and the proof to `refl`.
_ : to (located i) (one-order , i-left) ≡ (other-order , refl)
_ = refl
_ : from (located i) (other-order , refl) ≡ (one-order , i-left)
_ = refl

-- The moved test, which the driver prints: `i` went left and `j` right.
moved : ID → Bool
moved k = decide (tested k (leftTest [] left-first k)) other-order

_ : moved i ≡ true
_ = refl
_ : moved j ≡ false
_ = refl

------------------------------------------------------------------------
-- What the correspondence says nothing of: whether a search with little fuel is
-- exhausted. Neither order below has a derivation, and only one search shows it.

failure-first coin-first : Tree ⊤
failure-first = demand nat failᴺ (wholeᴺ 0) >>=ᵀ λ _ → demand nat left-coin (wholeᴺ 0)
coin-first    = demand nat left-coin (wholeᴺ 0) >>=ᵀ λ _ → demand nat failᴺ (wholeᴺ 0)

_ : search 0 [] failure-first ≡ outcome [] exhausted
_ = refl
_ : search 0 [] coin-first ≡ outcome [] cut
_ = refl
_ : search 1 [] coin-first ≡ outcome [] exhausted
_ = refl

no-status : ((n : Nat) → status (search n [] failure-first) ≡ status (search n [] coin-first)) → ⊥
no-status f = subst Exhausted (f 0) tt

-- A certificate of absence is a number, and to check it is to run the search. It
-- is a product of its own: a refutation as a proof can come from elsewhere, here
-- from the other order, and no certificate for this fuel follows from that.
absent? : {A : Set} → Nat → Tree A → Bool
absent? n t = none (search n [] t)
  where
  none : {A : Set} → Outcome A → Bool
  none (outcome []      exhausted) = true
  none (outcome []      cut)       = false
  none (outcome (_ ∷ _) _)         = false

certified : {A : Set} (n : Nat) (t : Tree A) → absent? n t ≡ true → NoAnswer t
certified n t e v d with search n [] t | exact {v = v} n [] t
... | outcome []      exhausted | f = from (f tt) d
certified n t () v d | outcome []      cut | f
certified n t () v d | outcome (_ ∷ _) _   | f

by-certificate : NoAnswer failure-first
by-certificate = certified 0 failure-first refl

by-correspondence : NoAnswer coin-first
by-correspondence tt d = by-certificate tt (to (fst (any-order nat nat left-coin failᴺ (wholeᴺ 0) (wholeᴺ 0) [])) d)

_ : absent? 0 coin-first ≡ false
_ = refl
_ : absent? 1 coin-first ≡ true
_ = refl
