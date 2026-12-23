{-# OPTIONS --safe --cubical-compatible #-}

-- The first experiment of CA4, as bounded by doc/REVIEW-CA3.md. One proof about the generated `double`, for
-- any argument, gives the statement for each program below that calls it. No
-- proof in the first part computes the answers of either side.
module Reuse where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Supplies
open import Kics.Examples hiding (one)
open import Link.Statement
open import Link.Runs
open import Link.Component
open import Link.Caller
open import Link.Double
open import Meaning.Demand hiding (join)
open import Meaning.Answers using (results; results≅)

------------------------------------------------------------------------
-- Places in the supply

within : (p : List Bool) (s : Supply) (i : ID) → Below (p ++ s) i → Below s i
within []          s i b = b
within (false ∷ p) s i b = within p s i (below-left (p ++ s) b)
within (true ∷ p)  s i b = within p s i (below-right (p ++ s) b)

-- Places on two sides of `s` share no identity.
sides : (p q : List Bool) (s : Supply) → Separate (p ++ left s) (q ++ right s)
sides p q s i a b = siblings s (within p (left s) i a) (within q (right s) i b)

------------------------------------------------------------------------
-- One coin

coin-closed : Closed coinᴱ coinᴸ
coin-closed = choice-closed zero-closed (suc-closed zero-closed)

coin-called : Closed (call coinᴱ ε) coinᴸ
coin-called = called₀ coin-closed

_ : AgreesFor links coin
_ = agrees coin-closed

other-component : Component otherᴱ otherᴸ
other-component = constant coin-closed left λ s i → below-left s

------------------------------------------------------------------------
-- A component called on a program without arguments, or used for a binding, at the
-- places where the generator puts the two

module CallOf {e : Exp (∅ ▸ nat) nat} {f : Supply → Natᴸ → Natᴸ} (C : Component e f) {g : Supply → Natᴸ} {a : Exp ∅ nat} (A : Closed a g) where
  by-call : Closed (call e (ε ▹ a)) (λ s → f (left s) (g (left (left (right s)))))
  by-call = called C A left (λ s → left (left (right s))) (λ s i → below-left s)
    (λ s → within (false ∷ false ∷ true ∷ []) s) (λ s i a b → sides [] (false ∷ false ∷ []) s i b a)
  by-bind : Closed (bindᵉ a e) (λ s → f (right s) (g (left (left s))))
  by-bind = bound C A right (λ s → left (left s)) (λ s i → below-right s)
    (λ s → within (false ∷ false ∷ []) s) (λ s → sides (false ∷ []) [] s)
  by-both : Closed (bindᵉ a (call e (ε ▹ var here))) (λ s → f (left (right s)) (g (left (left s))))
  by-both = bound (on-variable C) A (λ s → left (right s)) (λ s → left (left s))
    (λ s → within (false ∷ true ∷ []) s) (λ s → within (false ∷ false ∷ []) s) (λ s → sides (false ∷ []) (false ∷ []) s)

_ : AgreesFor links sharedByCall
_ = agrees (CallOf.by-call double-component coin-called)
_ : AgreesFor links sharedCoin
_ = agrees (CallOf.by-bind double-component coin-called)
_ : AgreesFor links boundFresh
_ = agrees (CallOf.by-bind double-component coin-called)
_ : AgreesFor links contracted
_ = agrees (CallOf.by-both double-component coin-called)
_ : AgreesFor links againAlone
_ = agrees (CallOf.by-call variable-itself coin-called)
_ : AgreesFor links otherAlone
_ = agrees (CallOf.by-call other-component coin-called)

-- The result is a closed program again, so it can be an argument in its turn.
doubled-twice : Closed (call doubleᴱ (ε ▹ sharedByCallᴱ)) (λ s → doubleᴸ (left s) (sharedByCallᴸ (left (left (right s)))))
doubled-twice = CallOf.by-call double-component (CallOf.by-call double-component coin-called)

------------------------------------------------------------------------
-- `bind x ⇐ coin inn pair x (f x)`, observed as a pair, for an `f` that uses the
-- choice of its caller, one that makes a choice of its own, and `double`. The one
-- theorem `caller` proves all three, and also a caller of two functions that both
-- choose, and two older examples.

private
  x-place first-place second-place : Supply
  x-place      = left (left [])
  first-place  = left (left (right []))
  second-place = left (left (right (right [])))

  x-first : Separate x-place first-place
  x-first = sides (false ∷ []) (false ∷ false ∷ []) []
  x-second : Separate x-place second-place
  x-second = sides (false ∷ []) (false ∷ false ∷ true ∷ []) []
  first-second : Separate first-place second-place
  first-second = sides (false ∷ []) (false ∷ false ∷ []) (right [])

  with-component : {e : Exp (∅ ▸ nat) nat} {f : Supply → Natᴸ → Natᴸ} → Component e f
                 → (v : Nat × Nat) → (bindᵉ (call coinᴱ ε) (pairᵉ (var here) (call e (ε ▹ var here))) yields v)
                 ≅ Derivation [] (observePair (pairᴸ (coinᴸ x-place) (f second-place (coinᴸ x-place)))) v
  with-component C = caller variable-itself (on-variable C) coin-called x-place first-place second-place x-first x-second first-second

_ : AgreesFor links withAgain
_ = with-component variable-itself
_ : AgreesFor links withOther
_ = with-component other-component
_ : AgreesFor links withDouble
_ = with-component double-component
_ : AgreesFor links twoOthers
_ = caller (on-variable other-component) (on-variable other-component) coin-called x-place first-place second-place x-first x-second first-second
_ : AgreesFor links sharedPair
_ = caller variable-itself variable-itself coin-called x-place first-place second-place x-first x-second first-second
_ : AgreesFor links orderedPair
_ = caller (constant coin-closed left λ s i → below-left s) variable-itself coin-called
      x-place (left (right [])) (right (right [])) (sides (false ∷ []) (false ∷ []) []) (sides (false ∷ []) (true ∷ []) []) (sides [] [] (right []))

------------------------------------------------------------------------
-- Handwritten answers, which none of the proofs above has used

_ : results withAgainᴱ ≡ (0 , 0) ∷ (1 , 1) ∷ []
_ = refl
_ : results withOtherᴱ ≡ (0 , 0) ∷ (0 , 1) ∷ (1 , 0) ∷ (1 , 1) ∷ []
_ = refl
_ : results withDoubleᴱ ≡ (0 , 0) ∷ (1 , 2) ∷ []
_ = refl

------------------------------------------------------------------------
-- `double` on the four kinds of argument that the review names

anyCoin : ID → Natᴸ
anyCoin i = choiceᴺ i zeroᴸ (sucᴸ zeroᴸ)

at : Decisions → Natᴸ → List Nat
at δ t = answers (search 9 δ (observeNat (doubleᴸ [] t)))

undecided : at [] (anyCoin (left [])) ≡ 0 ∷ 2 ∷ []
undecided = refl
decided-left : at ((left [] , false) ∷ []) (anyCoin (left [])) ≡ 0 ∷ []
decided-left = refl
decided-right : at ((left [] , true) ∷ []) (anyCoin (left [])) ≡ 2 ∷ []
decided-right = refl

-- `double failure` reaches nothing, and `double (suc failure)` its first
-- constructor and no more. The lemma applies to both.
failing : (p : Natᵖ) → Starts [] (doubleᴸ [] failᴺ) p → ⊥
failing p (_ , () , _)
failing-tail : Starts [] (doubleᴸ [] (sucᴸ failᴺ)) (sucᵖ ⊥ᵖ)
failing-tail = [] , inl tt , refl , refl
no-further : (p : Natᵖ) → Starts [] (doubleᴸ [] (sucᴸ failᴺ)) (sucᵖ (sucᵖ p)) → ⊥
no-further p (_ , inl _ , e , _) = subst (λ { (sucᵖ ⊥ᵖ) → ⊤ ; _ → ⊥ }) e tt
no-further p (_ , inr () , _)

------------------------------------------------------------------------
-- What answers in isolation can't show

-- 1. The caller's choices. On a coin alone the two functions have equal bags, also
-- in the source; so agreement on whole answers would let one stand for the other.
_ : results againAloneᴱ ≡ results otherAloneᴱ
_ = refl
_ : fst (runAll (observeNat (againAloneᴸ []))) ≡ fst (runAll (observeNat (otherAloneᴸ [])))
_ = refl

-- The interface refuses the exchange: if `otherᴸ` did what `again` says, `caller`
-- would turn the pair (0 , 1) of `withOther` into a derivation of `withAgain`.
other-isn't-again : Component againᴱ otherᴸ → ⊥
other-isn't-again C = absent (from (results≅ withAgainᴱ (0 , 1)) (from (with-component C (0 , 1)) (inl (inr refl))))
  where
  absent : (0 , 1) ∈ results withAgainᴱ → ⊥
  absent (inl e)       = no-pair (cong snd e)
    where
    no-pair : 0 ≡ 1 → ⊥
    no-pair e = subst (λ { zero → ⊤ ; (suc _) → ⊥ }) e tt
  absent (inr (inl e)) = subst (λ { zero → ⊥ ; (suc _) → ⊤ }) (cong fst e) tt

-- 2. Partial demand. Neither program has an answer, and `isZero` tells them apart.
_ : results sucFailureᴱ ≡ []
_ = refl
_ : results {nat} failᵉ ≡ []
_ = refl
_ : results zeroTestᴱ ≡ 0 ∷ []
_ = refl
_ : results failedTestᴱ ≡ []
_ = refl

-- So no rule that looks at whole answers alone can allow one for the other.
WholeAnswersSuffice : Set
WholeAnswersSuffice = (t u : Natᴸ) → SameBag (fst (runAll (observeNat t))) (fst (runAll (observeNat u)))
                    → SameBag (fst (runAll (observeNat (isZeroᴸ [] t)))) (fst (runAll (observeNat (isZeroᴸ [] u))))

they-don't : WholeAnswersSuffice → ⊥
they-don't f = to (f (sucᴸ failᴺ) failᴺ (λ v → id≅) 0) (inl refl)

-- The interface sees it, since it counts the part that has been reached.
reached : Starts [] (sucᴸ failᴺ) (sucᵖ ⊥ᵖ)
reached = [] , inl tt , refl , refl
not-reached : (p : Natᵖ) → Starts [] failᴺ p → ⊥
not-reached p (_ , () , _)

-- 3. The premise. When the caller's coin has the identity that the callee will
-- allocate, the two are one choice and two of the four pairs are lost.
collided : answers (search 9 [] (observePair (pairᴸ (anyCoin (left [])) (otherᴸ [] (anyCoin (left [])))))) ≡ (0 , 0) ∷ (1 , 1) ∷ []
collided = refl
kept-apart : answers (search 9 [] (observePair (pairᴸ (anyCoin (left [])) (otherᴸ (right []) (anyCoin (left [])))))) ≡ (0 , 0) ∷ (0 , 1) ∷ (1 , 0) ∷ (1 , 1) ∷ []
kept-apart = refl
premise-fails : Foreign [] (anyCoin (left [])) → ⊥
premise-fails f = f (left []) (inl refl) (below-left [] (own (left [])))
premise-holds : Foreign (right []) (anyCoin (left []))
premise-holds i (inl refl) b = siblings [] (own (left [])) b
premise-holds i (inr (inl ())) b
premise-holds i (inr (inr ())) b
