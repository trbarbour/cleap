{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24B, small numbers with small allowances, on both stores. `deep` (CA12A) has the
-- answers 2 and 1, after 3 and 8 of its 9 transitions, with the first limit 1. Its search
-- goes through a second round. Then the two checks that are wrong on purpose.
module CA24B.Controls where

open import Kics.Base
open import Kics.Bag using (trans; sym; cong; subst)
open import Kics.Runtime
open import CA11J.Rounds using (_answers-within_; more)
open import CA11J.RoundsStores
open import CA11J.RoundsCertified using (more-is)
open import CA12A.Controls using (deep)
open import CA20J.Checkpoint using (all-of-it)
open import CA22A.Replay using (after-transitions)
open import CA22M.Client using (Shown; there; missing; no-such-number)
open import CA22M.Exact using (countdown; unmet)
open import CA24B.Checking
open import CA24B.Exact
open import CA24B.Wrong
import CA23B.Forgetful as Listed

-- What a client sees: the next answers after the place, that the number is refused, or how
-- many transitions are missing.
data Seen : Set where
  then    : List Nat → Status → Seen
  refused : Seen
  lacking : Nat → Seen

seen : (h : Keeping) {first : Nat} {t : Tree Nat} {T : Nat} → Verified h first t T → Seen
seen h (success x)   = after (more-in h (100 answers-within 100) x)
  where
  after : List Nat × SessionIn h Nat → Seen
  after (vs , y) = then vs (state-in h y)
seen h invalid       = refused
seen h (pending r _) = lacking (suc r)

checked : Keeping → Nat → List Nat → Seen
checked h T ws = seen h (in-calls ws (begin h 1 deep T))

-- The same for both stores.
Both-see : Nat → List Nat → Seen → Set
Both-see T ws s = (checked list T ws ≡ s) × (checked compressed T ws ≡ s)

huge : Nat
huge = 1000000000000000000000000000000

opaque
  unfolding go-on Listed.go-on after-transitions more-is more moreᶜ clamped

  nothing-to-do : Both-see 0 [] (then (2 ∷ 1 ∷ []) exhausted) × Both-see 3 (0 ∷ 0 ∷ []) (lacking 3)
  nothing-to-do = (refl , refl) , (refl , refl)

  around-it : Both-see 3 (2 ∷ []) (lacking 1) × (Both-see 3 (3 ∷ []) (then (1 ∷ []) exhausted) × Both-see 3 (100 ∷ []) (then (1 ∷ []) exhausted))
  around-it = (refl , refl) , ((refl , refl) , (refl , refl))

  -- The final transition, in one call, in two, and alone.
  at-the-end : Both-see 9 (9 ∷ []) (then [] exhausted) × (Both-see 9 (4 ∷ 5 ∷ []) (then [] exhausted) × Both-see 9 (8 ∷ 1 ∷ []) (then [] exhausted))
  at-the-end = (refl , refl) , ((refl , refl) , (refl , refl))

  -- One past it, by a call that passes the end, one that stops there, and one after.
  past-the-end : Both-see 10 (100 ∷ []) refused × (Both-see 10 (9 ∷ []) refused × (Both-see 10 (8 ∷ []) (lacking 2) × Both-see 10 (8 ∷ 2 ∷ []) refused))
  past-the-end = (refl , refl) , ((refl , refl) , ((refl , refl) , (refl , refl)))
  far-past : Both-see huge (100 ∷ []) refused × Both-see huge (8 ∷ []) (lacking 999999999999999999999999999992)
  far-past = (refl , refl) , (refl , refl)

  -- What is said after every call, and the transitions of all calls.
  call-by-call : (said (4 ∷ 0 ∷ 4 ∷ 4 ∷ []) (begin compressed 1 deep 9) ≡ missing 5 ∷ missing 5 ∷ missing 1 ∷ there ∷ [])
               × (said (4 ∷ 0 ∷ 5 ∷ 4 ∷ []) (begin compressed 1 deep 10) ≡ missing 6 ∷ missing 6 ∷ no-such-number ∷ no-such-number ∷ [])
  call-by-call = refl , refl
  its-work : (work-in (100 ∷ 100 ∷ []) (begin compressed 1 deep huge) ≡ 9) × ((work-in (2 ∷ 2 ∷ 2 ∷ []) (begin compressed 1 deep 3) ≡ 3) × (work-in (100 ∷ 100 ∷ []) (begin list 1 deep huge) ≡ 9))
  its-work = refl , (refl , refl)

  ----------------------------------------------------------------------
  -- Clamping. It shows with a number past the end and an allowance that reaches it. An
  -- allowance that stops at the end, or a very large number, doesn't show it.

  takes-it : (h : Keeping) → seen h (clamped 100 (begin h 1 deep 10)) ≡ then [] exhausted
  takes-it list       = refl
  takes-it compressed = refl
  looks-right : (h : Keeping) → (seen h (clamped 9 (begin h 1 deep 10)) ≡ refused) × (seen h (clamped 100 (begin h 1 deep huge)) ≡ refused)
  looks-right list       = refl , refl
  looks-right compressed = refl , refl

  its-verdict : (h : Keeping) → verdict-of (clamped 100 (begin h 1 deep 10)) ≡ there
  its-verdict list       = refl
  its-verdict compressed = refl

-- `says-overrun` for one call can't be proved of it.
clamped-wrong : (h : Keeping) → ((w : Nat) → verdict-of (clamped w (begin h 1 deep 10)) ∷ [] ≡ countdown (unmet 0) (w ∷ []) 9) → ⊥
clamped-wrong h claim = subst Found (trans (cong (_∷ []) (sym (its-verdict h))) (claim 100)) tt
  where
  Found : List (Shown Nat) → Set
  Found (there ∷ _) = ⊤
  Found _           = ⊥

nine : all-of-it 1 deep ≡ 9
nine = refl
