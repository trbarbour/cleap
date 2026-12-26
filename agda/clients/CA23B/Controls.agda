{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23B, small numbers with small allowances. `deep` (CA12A) has the answers 2 and 1,
-- after 3 and 8 of its 9 transitions, with the first limit 1. `sevens` has eight equal
-- answers. Then the check that clamps, which is wrong on purpose.
module CA23B.Controls where

open import Kics.Base
open import Kics.Bag using (trans; subst)
open import Kics.Runtime
open import CA11J.Rounds
open import CA11J.RoundsCertified using (more-is)
open import CA12A.Controls using (deep)
open import CA20J.Checkpoint using (having-spent; resume)
open import CA22A.Replay using (after-transitions)
open import CA23B.Forgetful
open import CA23B.Clamped
open import CA23B.Same

-- What a client sees: the next answers after the place, that the number is refused, or how
-- many transitions are missing.
data Seen : Set where
  then    : List Nat → Status → Seen
  refused : Seen
  missing : Nat → Seen

seen : {first : Nat} {t : Tree Nat} {T : Nat} → Verified first t T → Seen
seen (success x)             = after (more (100 answers-within 100) x)
  where
  after : List Nat × Session Nat → Seen
  after (vs , y) = then vs (state-of x)
seen invalid                 = refused
seen (pending (r left-at _)) = missing (suc r)

checked : Nat → List Nat → Seen
checked T ws = seen (in-calls ws (begin 1 deep T))

huge : Nat
huge = 1000000000000000000000000000000

same-leaves : Nat → List Bool → Tree Nat
same-leaves zero    p = ret 7
same-leaves (suc n) p = choice p (same-leaves n (false ∷ p)) (same-leaves n (true ∷ p))
sevens : Tree Nat
sevens = same-leaves 3 []

opaque
  unfolding go-on after-transitions more-is clamped

  -- Zero is settled before any call. Any other number needs an allowance.
  nothing-to-do : begin 1 deep 0 ≡ success (by-rounds 1 deep)
  nothing-to-do = refl
  no-allowance : checked 3 (0 ∷ 0 ∷ []) ≡ missing 3
  no-allowance = refl
  around-it : (checked 3 (2 ∷ []) ≡ missing 1) × ((checked 3 (3 ∷ []) ≡ then (1 ∷ []) cut) × (checked 3 (100 ∷ []) ≡ then (1 ∷ []) cut))
  around-it = refl , (refl , refl)

  -- The final transition, in one call, in two, and alone.
  at-the-end : (checked 9 (9 ∷ []) ≡ then [] exhausted) × ((checked 9 (4 ∷ 5 ∷ []) ≡ then [] exhausted) × (checked 9 (8 ∷ 1 ∷ []) ≡ then [] exhausted))
  at-the-end = refl , (refl , refl)

  -- One past it, by a call that passes the end, one that stops there, and one after.
  past-the-end : (checked 10 (100 ∷ []) ≡ refused) × ((checked 10 (9 ∷ []) ≡ refused) × ((checked 10 (8 ∷ []) ≡ missing 2) × (checked 10 (8 ∷ 2 ∷ []) ≡ refused)))
  past-the-end = refl , (refl , (refl , refl))
  far-past : (checked huge (100 ∷ []) ≡ refused) × (checked huge (8 ∷ []) ≡ missing 999999999999999999999999999992)
  far-past = refl , refl

  its-work : (work-in (100 ∷ 100 ∷ []) (begin 1 deep huge) ≡ 9) × (work-in (2 ∷ 2 ∷ 2 ∷ []) (begin 1 deep 3) ≡ 3)
  its-work = refl , refl

  -- Equal answers in a row. The place counts transitions, and not answers: 7 choices and 8
  -- answers, depth first. After 5 there are two answers, and after 6 as well.
  equal-answers : (seen (in-calls (5 ∷ []) (begin 3 sevens 5)) ≡ then (7 ∷ 7 ∷ 7 ∷ 7 ∷ 7 ∷ 7 ∷ []) cut)
                × ((seen (in-calls (2 ∷ 9 ∷ []) (begin 3 sevens 7)) ≡ then (7 ∷ 7 ∷ 7 ∷ 7 ∷ 7 ∷ []) cut) × (seen (in-calls (2 ∷ 99 ∷ []) (begin 3 sevens 16)) ≡ refused))
  equal-answers = refl , (refl , refl)

------------------------------------------------------------------------
-- Clamping

  -- A call whose allowance reaches the number takes it, and says that the search is over.
  takes-it : (seen (clamped 10 (begin 1 deep 10)) ≡ then [] exhausted) × ((seen (clamped 2 (clamped 8 (begin 1 deep 10))) ≡ then [] exhausted) × (seen (clamped 100 (begin 1 deep 77)) ≡ then [] exhausted))
  takes-it = refl , (refl , refl)
  -- With less it is refused, though the call passes the end. So neither an allowance that
  -- stops at the end nor a very large number shows the fault.
  looks-right : (seen (clamped 9 (begin 1 deep 10)) ≡ refused) × ((seen (clamped 1 (clamped 8 (begin 1 deep 10))) ≡ refused) × (seen (clamped 100 (begin 1 deep huge)) ≡ refused))
  looks-right = refl , (refl , refl)

  says-yes : verdict 1 deep 10 (clamped 100 (begin 1 deep 10)) ≡ just (just (session [] []))
  says-yes = refl
  is-none : place-of 1 deep 10 (resume {first = 1} {t = deep} (having-spent 10)) ≡ nothing
  is-none = refl

-- `never-wrong` for one call can't be proved of it.
clamped-wrong : ((w : Nat) (y : Maybe (Session Nat)) → verdict 1 deep 10 (clamped w (begin 1 deep 10)) ≡ just y → y ≡ place-of 1 deep 10 (resume {first = 1} {t = deep} (having-spent 10))) → ⊥
clamped-wrong h = subst (λ { nothing → ⊥ ; (just _) → ⊤ }) (trans (h 100 (just (session [] [])) says-yes) is-none) tt
