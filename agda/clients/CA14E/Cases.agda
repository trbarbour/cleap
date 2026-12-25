{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14E, part 6. The controls. The expected lists are written by hand. A row is an
-- answer with what its final decisions say of three identities: the outer coin, the coin
-- in the first field and that in the second. `L` and `R` are its two sides, and `-` says
-- that it wasn't flipped.
module CA14E.Cases where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Supplies using (sides)
open import Kics.Types
open import Kics.Examples using (coinᴸ; coinᴱ)
open import Meaning.Demand hiding (join; only)
open import Meaning.Answers using (complete; results)
open import Link.Follow
open import Link.Read
open import Link.Translate hiding (below)
open import CA9C.Observers using (all-answers)
open import CA9C.Cases using (positions; reports; L; R; -)
open import CA12G.Source
open import CA14E.Scope
open import CA14E.Link
open import CA14E.Programs
open import CA14E.Expected using (looks; apart; with-x; doubled; tally; Tally; matchedᴹ; matchedSecondᴹ; twiceFirstᴹ; twiceBackᴹ; secondᴹ; keepᴹ)
import CA14E.Expected as Hand

------------------------------------------------------------------------
-- The two computations

Rows : Set
Rows = List (Nat × (Maybe Bool × (Maybe Bool × Maybe Bool)))

Three : Set
Three = ID × (ID × ID)

private
  see : Three → Decisions → Maybe Bool × (Maybe Bool × Maybe Bool)
  see (i , j , k) δ = decided i δ , decided j δ , decided k δ

-- Every source derivation of a number, with the decisions that the translation reads
-- off it; and every answer of the program's exact search, with its final decisions.
source-rows : Three → {s : Scoped ∅ nat} {f : Envᴸ ∅ → Natᴸ} {A : Region} → Trˢ s f A → Rows
source-rows ids {s} t = each (positions (⟦ s ⟧ˢ tt)) λ { ((_ , p) , x) → each (complete nat p) λ v →
  one (v , see ids (choicesˢ t (to (derivationsˢ s tt _) x))) }

program-rows : Three → (Supply → Natᴸ) → Rows
program-rows ids f = each (reports (observeNat (f []))) λ { (v , δ) → one (v , see ids δ) }

both-rows : Three → {s : Scoped ∅ nat} (f : Supply → Natᴸ) {A : Region} → Trˢ s (λ _ → f []) A → Rows → Set
both-rows ids f t rows = (source-rows ids t ≡ rows) × (program-rows ids f ≡ rows)

outer-coin : ID
outer-coin = left (left [])
-- Beneath one binder the coins of the fields, and beneath two the coin `d`, shown twice.
fields-apart one-draw : Three
fields-apart = outer-coin , left (left (pair-place (right []))) , left (left (right (pair-place (right []))))
one-draw     = outer-coin , left (left (right [])) , left (left (right []))

------------------------------------------------------------------------
-- 1. Two fresh draws in the pair. `matched` passes where the outer value is the first
-- field, and answers with the second.

matchedApartˡ : both-rows fields-apart matchedApartᴸ matchedApartᵗ ((0 , L , L , L) ∷ (1 , L , L , R) ∷ (0 , R , R , L) ∷ (1 , R , R , R) ∷ [])
matchedApartˡ = refl , refl
matchedSecondApartˡ : both-rows fields-apart matchedSecondApartᴸ matchedSecondApartᵗ ((0 , L , L , L) ∷ (1 , L , R , L) ∷ (0 , R , L , R) ∷ (1 , R , R , R) ∷ [])
matchedSecondApartˡ = refl , refl
twiceFirstApartˡ : (source-rows fields-apart twiceFirstApartᵗ ≡ (0 , L , L , -) ∷ (0 , L , R , -) ∷ (1 , R , L , -) ∷ (1 , R , R , -) ∷ [])
  × (program-rows fields-apart twiceFirstApartᴸ ≡ (0 , L , L , -) ∷ (1 , R , L , -) ∷ (0 , L , R , -) ∷ (1 , R , R , -) ∷ [])
twiceFirstApartˡ = refl , refl
twiceBackApartˡ : both-rows fields-apart twiceBackApartᴸ twiceBackApartᵗ ((0 , - , L , -) ∷ (1 , - , R , -) ∷ [])
twiceBackApartˡ = refl , refl
secondApartˡ : both-rows fields-apart secondApartᴸ secondApartᵗ ((0 , - , - , L) ∷ (1 , - , - , R) ∷ [])
secondApartˡ = refl , refl
keepApartˡ : both-rows fields-apart keepApartᴸ keepApartᵗ ((0 , L , - , -) ∷ (1 , R , - , -) ∷ [])
keepApartˡ = refl , refl

------------------------------------------------------------------------
-- 2. The outer value in the first field, beside a fresh draw. That draw is in the second
-- field, and the first shows no draw of its own.

matchedWithXˡ : both-rows fields-apart matchedWithXᴸ matchedWithXᵗ ((0 , L , - , L) ∷ (1 , L , - , R) ∷ (0 , R , - , L) ∷ (1 , R , - , R) ∷ [])
matchedWithXˡ = refl , refl
matchedSecondWithXˡ : both-rows fields-apart matchedSecondWithXᴸ matchedSecondWithXᵗ ((0 , L , - , L) ∷ (1 , R , - , R) ∷ [])
matchedSecondWithXˡ = refl , refl
twiceFirstWithXˡ : both-rows fields-apart twiceFirstWithXᴸ twiceFirstWithXᵗ ((0 , L , - , -) ∷ (1 , R , - , -) ∷ [])
twiceFirstWithXˡ = refl , refl
twiceBackWithXˡ : both-rows fields-apart twiceBackWithXᴸ twiceBackWithXᵗ ((0 , L , - , -) ∷ (1 , R , - , -) ∷ [])
twiceBackWithXˡ = refl , refl
secondWithXˡ : both-rows fields-apart secondWithXᴸ secondWithXᵗ ((0 , - , - , L) ∷ (1 , - , - , R) ∷ [])
secondWithXˡ = refl , refl
keepWithXˡ : both-rows fields-apart keepWithXᴸ keepWithXᵗ ((0 , L , - , -) ∷ (1 , R , - , -) ∷ [])
keepWithXˡ = refl , refl

------------------------------------------------------------------------
-- 3. One more draw beneath a second binder, in both fields.

matchedDoubledˡ : both-rows one-draw matchedDoubledᴸ matchedDoubledᵗ ((0 , L , L , L) ∷ (1 , R , R , R) ∷ [])
matchedDoubledˡ = refl , refl
matchedSecondDoubledˡ : both-rows one-draw matchedSecondDoubledᴸ matchedSecondDoubledᵗ ((0 , L , L , L) ∷ (1 , R , R , R) ∷ [])
matchedSecondDoubledˡ = refl , refl
twiceFirstDoubledˡ : (source-rows one-draw twiceFirstDoubledᵗ ≡ (0 , L , L , L) ∷ (0 , L , R , R) ∷ (1 , R , L , L) ∷ (1 , R , R , R) ∷ [])
  × (program-rows one-draw twiceFirstDoubledᴸ ≡ (0 , L , L , L) ∷ (1 , R , L , L) ∷ (0 , L , R , R) ∷ (1 , R , R , R) ∷ [])
twiceFirstDoubledˡ = refl , refl
twiceBackDoubledˡ : both-rows one-draw twiceBackDoubledᴸ twiceBackDoubledᵗ ((0 , - , L , L) ∷ (1 , - , R , R) ∷ [])
twiceBackDoubledˡ = refl , refl
secondDoubledˡ : both-rows one-draw secondDoubledᴸ secondDoubledᵗ ((0 , - , L , L) ∷ (1 , - , R , R) ∷ [])
secondDoubledˡ = refl , refl
keepDoubledˡ : both-rows one-draw keepDoubledᴸ keepDoubledᵗ ((0 , L , - , -) ∷ (1 , R , - , -) ∷ [])
keepDoubledˡ = refl , refl

------------------------------------------------------------------------
-- 4. Failures. A constructed pair with failing fields is enough for `keep`, and a failure
-- before the pair isn't. An outer value that nobody reads may fail.

matchedHollowˡ : both-rows fields-apart matchedHollowᴸ matchedHollowᵗ ([])
matchedHollowˡ = refl , refl
keepHollowˡ : both-rows fields-apart keepHollowᴸ keepHollowᵗ ((0 , L , - , -) ∷ (1 , R , - , -) ∷ [])
keepHollowˡ = refl , refl
matchedNoPairˡ : both-rows fields-apart matchedNoPairᴸ matchedNoPairᵗ ([])
matchedNoPairˡ = refl , refl
keepNoPairˡ : both-rows fields-apart keepNoPairᴸ keepNoPairᵗ ([])
keepNoPairˡ = refl , refl
keepNoOuterˡ : both-rows fields-apart keepNoOuterᴸ keepNoOuterᵗ ([])
keepNoOuterˡ = refl , refl
secondNoOuterˡ : both-rows fields-apart secondNoOuterᴸ secondNoOuterᵗ ((1 , - , - , -) ∷ [])
secondNoOuterˡ = refl , refl

------------------------------------------------------------------------
-- 5. Numbers in place of draws: 2 with (2 , 5), 5 with (2 , 5), and 2 with (5 , 5)

matchedFirstˡ : both-rows fields-apart matchedFirstᴸ matchedFirstᵗ ((5 , - , - , -) ∷ [])
matchedFirstˡ = refl , refl
matchedSecondOnlyˡ : both-rows fields-apart matchedSecondOnlyᴸ matchedSecondOnlyᵗ ([])
matchedSecondOnlyˡ = refl , refl
matchedNoneˡ : both-rows fields-apart matchedNoneᴸ matchedNoneᵗ ([])
matchedNoneˡ = refl , refl
swappedFirstˡ : both-rows fields-apart swappedFirstᴸ swappedFirstᵗ ([])
swappedFirstˡ = refl , refl
swappedSecondOnlyˡ : both-rows fields-apart swappedSecondOnlyᴸ swappedSecondOnlyᵗ ((2 , - , - , -) ∷ [])
swappedSecondOnlyˡ = refl , refl

-- The same three for an arm that is given as a term. Of the correct one and three wrong
-- ones, no two give the same.
answersˢ : Scoped ∅ nat → List Nat
answersˢ s = each (⟦ s ⟧ˢ tt) λ { (_ , p) → complete nat p }

on-numbers : Hand.Arm → List (List Nat)
on-numbers b = at-three 2 2 5 ∷ at-three 5 2 5 ∷ at-three 2 5 5 ∷ []
  where
  at-three : Nat → Nat → Nat → List Nat
  at-three x m n = answersˢ (binding (numeral x) (matching (pairᵉ (numeral m) (numeral n) of-pair b)))

numbers-tell : (on-numbers Hand.matched       ≡ (5 ∷ []) ∷ []       ∷ []       ∷ [])
             × (on-numbers Hand.matchedSecond ≡ []       ∷ (2 ∷ []) ∷ []       ∷ [])
             × (on-numbers Hand.unshifted     ≡ []       ∷ []       ∷ (5 ∷ []) ∷ [])
             × (on-numbers Hand.shifted-once  ≡ (5 ∷ []) ∷ (5 ∷ []) ∷ (5 ∷ []) ∷ [])
numbers-tell = refl , refl , refl , refl

-- With coins, the answers alone can miss a wrong arm. Three pairs, as in sections 1 to 3.
on-coins : Hand.Arm → List Tally
on-coins b = tally (answersˢ (binding (call coinᴱ ε) (matching (apartᴱ of-pair b))))
           ∷ tally (answersˢ (binding (call coinᴱ ε) (matching (with-xᴱ of-pair b)))) ∷ []

coins-tell : (on-coins Hand.matched       ≡ (2 , 2 , 0) ∷ (2 , 2 , 0) ∷ [])
           × (on-coins Hand.matchedSecond ≡ (2 , 2 , 0) ∷ (1 , 1 , 0) ∷ [])
           × (on-coins Hand.unshifted     ≡ (1 , 1 , 0) ∷ (1 , 1 , 0) ∷ [])
           × (on-coins Hand.shifted-once  ≡ (2 , 2 , 0) ∷ (2 , 2 , 0) ∷ [])
coins-tell = refl , refl , refl , refl

------------------------------------------------------------------------
-- 6. Shared or fresh? How often 0 and 1 are answers, by the meaning for plain numbers in
-- CA14E.Expected and by the program. Where a guard has one tally for two of the pairs,
-- its answers don't tell these pairs apart.

answers-of : (Supply → Natᴸ) → Tally
answers-of f = tally (all-answers (observeNat (f [])))

matched-tallies : (tally (apart (looks true true true) matchedᴹ) ≡ (2 , 2 , 0)) × (tally (with-x (looks true true true) matchedᴹ) ≡ (2 , 2 , 0)) × (tally (doubled (looks true true true) matchedᴹ) ≡ (1 , 1 , 0))
  × (answers-of matchedApartᴸ ≡ (2 , 2 , 0)) × (answers-of matchedWithXᴸ ≡ (2 , 2 , 0)) × (answers-of matchedDoubledᴸ ≡ (1 , 1 , 0))
matched-tallies = refl , refl , refl , refl , refl , refl
matchedSecond-tallies : (tally (apart (looks true true true) matchedSecondᴹ) ≡ (2 , 2 , 0)) × (tally (with-x (looks true true true) matchedSecondᴹ) ≡ (1 , 1 , 0)) × (tally (doubled (looks true true true) matchedSecondᴹ) ≡ (1 , 1 , 0))
  × (answers-of matchedSecondApartᴸ ≡ (2 , 2 , 0)) × (answers-of matchedSecondWithXᴸ ≡ (1 , 1 , 0)) × (answers-of matchedSecondDoubledᴸ ≡ (1 , 1 , 0))
matchedSecond-tallies = refl , refl , refl , refl , refl , refl
twiceFirst-tallies : (tally (apart (looks true true false) twiceFirstᴹ) ≡ (2 , 2 , 0)) × (tally (with-x (looks true true false) twiceFirstᴹ) ≡ (1 , 1 , 0)) × (tally (doubled (looks true true false) twiceFirstᴹ) ≡ (2 , 2 , 0))
  × (answers-of twiceFirstApartᴸ ≡ (2 , 2 , 0)) × (answers-of twiceFirstWithXᴸ ≡ (1 , 1 , 0)) × (answers-of twiceFirstDoubledᴸ ≡ (2 , 2 , 0))
twiceFirst-tallies = refl , refl , refl , refl , refl , refl
twiceBack-tallies : (tally (apart (looks false true false) twiceBackᴹ) ≡ (1 , 1 , 0)) × (tally (with-x (looks false true false) twiceBackᴹ) ≡ (1 , 1 , 0)) × (tally (doubled (looks false true false) twiceBackᴹ) ≡ (1 , 1 , 0))
  × (answers-of twiceBackApartᴸ ≡ (1 , 1 , 0)) × (answers-of twiceBackWithXᴸ ≡ (1 , 1 , 0)) × (answers-of twiceBackDoubledᴸ ≡ (1 , 1 , 0))
twiceBack-tallies = refl , refl , refl , refl , refl , refl
second-tallies : (tally (apart (looks false false true) secondᴹ) ≡ (1 , 1 , 0)) × (tally (with-x (looks false false true) secondᴹ) ≡ (1 , 1 , 0)) × (tally (doubled (looks false false true) secondᴹ) ≡ (1 , 1 , 0))
  × (answers-of secondApartᴸ ≡ (1 , 1 , 0)) × (answers-of secondWithXᴸ ≡ (1 , 1 , 0)) × (answers-of secondDoubledᴸ ≡ (1 , 1 , 0))
second-tallies = refl , refl , refl , refl , refl , refl
keep-tallies : (tally (apart (looks true false false) keepᴹ) ≡ (1 , 1 , 0)) × (tally (with-x (looks true false false) keepᴹ) ≡ (1 , 1 , 0)) × (tally (doubled (looks true false false) keepᴹ) ≡ (1 , 1 , 0))
  × (answers-of keepApartᴸ ≡ (1 , 1 , 0)) × (answers-of keepWithXᴸ ≡ (1 , 1 , 0)) × (answers-of keepDoubledᴸ ≡ (1 , 1 , 0))
keep-tallies = refl , refl , refl , refl , refl , refl

-- If each use of the first field were a draw of its own, `twiceFirst` would have the same
-- answers, with the same frequencies. `twiceBack` has twice as many then.
redraw-unseen : answers-of redrawnFirstᴸ ≡ answers-of twiceFirstApartᴸ
redraw-unseen = refl
redraw-seen : (answers-of redrawnBackᴸ ≡ (2 , 2 , 0)) × (answers-of twiceBackApartᴸ ≡ (1 , 1 , 0))
redraw-seen = refl , refl

------------------------------------------------------------------------
-- 7. The theorem at these programs: for every number, and with the final decisions

matched-agrees : (v : Nat) → _yieldsˢ_ {nat} (Apartˢ matchedᵍ) v ≅ Derivation [] (observeNat (matchedApartᴸ [])) v
matched-agrees = closedˢ matchedApartᴸ matchedApartᵗ
matched-labels : (v : Nat) (d : _yieldsˢ_ {nat} (Apartˢ matchedᵍ) v)
               → final [] (observeNat (matchedApartᴸ [])) (to (matched-agrees v) d) ≈ choicesˢ matchedApartᵗ d
matched-labels = closed-labelsˢ matchedApartᴸ matchedApartᵗ
two-binders-agree : (v : Nat) → _yieldsˢ_ {nat} (Doubledˢ twiceFirstᵍ) v ≅ Derivation [] (observeNat (twiceFirstDoubledᴸ [])) v
two-binders-agree = closedˢ twiceFirstDoubledᴸ twiceFirstDoubledᵗ

-- An open program. The caller's value is a coin of its own, already decided to be 1. It
-- is bound again beneath the caller's scope, and it is the first field as well.
c : ID
c = right []

caller : Envᴸ One
caller = tt , coinᴸ c

decided-c : Decisions
decided-c = (c , true) ∷ []

private
  f₀ : Supply
  f₀ = left []

  elsewhere : (i : ID) → Regions f₀ ∋ i → i ≡ c → ⊥
  elsewhere i (inl a) e             = sides (false ∷ []) [] [] i a ([] , e)
  elsewhere i (inr (inl a)) e       = sides (false ∷ true ∷ true ∷ true ∷ []) [] [] i a ([] , e)
  elsewhere i (inr (inr a)) e       = sides (false ∷ true ∷ []) [] [] i a ([] , e)

  clear-c : (i : ID) → Regions f₀ ∋ i → decided i decided-c ≡ nothing
  clear-c i a = trans (decided-other i c true [] (elsewhere i a)) refl

  not-mine : (i : ID) → Insideᴱ One i caller → Regions f₀ ∋ i → ⊥
  not-mine i (inl ())
  not-mine i (inr (inl e)) a = elsewhere i a e
  not-mine i (inr (inr (inl ())))
  not-mine i (inr (inr (inr ())))

module Calledˢ (v : Nat) = Observedˢ (calledᵗ f₀) decided-c caller clear-c not-mine v

-- The coin is asked for twice and decided once, by the caller. Only the draw of the second
-- field is open.
called-answers : (answers (search 9 decided-c (observeNat (calledᴸ f₀ (coinᴸ c)))) ≡ 0 ∷ 1 ∷ [])
               × (height (observeNat (calledᴸ f₀ (coinᴸ c))) ≡ 3)
called-answers = refl , refl

-- One of the two, with what it demands of the caller's value, and its final decisions.
called-one : Calledˢ.Answerᴹ 1
called-one = to (Calledˢ.answers≅ 1) (inr refl)
asks-caller : fst called-one ≡ (tt , sucᵖ zeroᵖ)
asks-caller = refl
called-ends : (decided c (Calledˢ.ended 1 called-one) ≡ just true)
            × (decided (left (left (right (pair-place (right f₀))))) (Calledˢ.ended 1 called-one) ≡ just true)
            × (decided (left (left (pair-place (right f₀)))) (Calledˢ.ended 1 called-one) ≡ nothing)
called-ends = refl , refl , refl
