{-# OPTIONS --safe --cubical-compatible #-}

-- What the evidence of CA13E.Beside tells apart. The programs with a fault are written by
-- hand, in the form that the generator gives its own.
module CA13E.Controls where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Supplies using (own)
open import Kics.Types
open import Kics.Examples hiding (one; twice)
open import Meaning.Demand hiding (join)
open import Meaning.Answers using (results; results≅)
open import Link.Read
open import Link.Translate
open import Link.Places
open import Link.Correct using (closed-correct)
open import Translated using (+ᵗ; coinᵗ)
open import CA13E.Beside
open import CA13E.Step
open import CA13E.Equations
open import CA13E.Programs
open import CA13E.Applied

private
  one≢two : 1 ≡ 2 → ⊥
  one≢two e = subst (λ { (suc zero) → ⊤ ; _ → ⊥ }) e tt

  zero≢one : 0 ≡ 1 → ⊥
  zero≢one e = subst (λ { zero → ⊤ ; _ → ⊥ }) e tt

  zero≢two : 0 ≡ 2 → ⊥
  zero≢two e = subst (λ { zero → ⊤ ; _ → ⊥ }) e tt

  found : Lifted nat → Nat → Outcome Nat
  found n f = search f [] (observeNat n)

------------------------------------------------------------------------
-- 1. A parent that isn't the root

parent : Supply
parent = right (left [])

-- Both choices are inside the parent, and the call is at `left (right parent)`.
_ : observeNat (upToᴸ parent (sucᴸ (sucᴸ zeroᴸ)))
  ≡ choice (true ∷ false ∷ []) (ret 2) (choice (false ∷ true ∷ true ∷ false ∷ []) (ret 1) (ret 0))
_ = refl

-- The certificate at that parent proves that the two choices are kept apart.
upTo-at-parent : (k : Nat) → (_yields_ {nat} (call upToᴱ (ε ▹ sucᵉ (sucᵉ zeroᵉ))) k)
               ≅ Derivation [] (observeNat (upToᴸ (left parent) (sucᴸ (sucᴸ zeroᴸ)))) k
upTo-at-parent k = closed-correct (λ _ → upToᴸ (left parent) (sucᴸ (sucᴸ zeroᴸ)))
  (call⁺ parent (one-arg⁺ (right parent) (suc⁺ (left (right parent)) (suc⁺ (left (left (right parent))) (zero⁺ (left (left (left (right parent)))))))) (upToᵗ (left parent))) k

-- With the bits put BEHIND the parent, nothing changes at the root, so a test at the root
-- can't see the mistake. At a parent the call can leave the parent's room.
behind : Turns → Supply → Supply
behind t s = s ++ path t

same-at-root : (t : Turns) → behind t [] ≡ follow t []
same-at-root t = refl

leaves-the-parent : below (behind (L ∷ L ∷ []) (right [])) ⊆ below (right []) → ⊥
leaves-the-parent into = outside (into _ (own _))
  where
  bits : List Bool → Nat
  bits []      = zero
  bits (_ ∷ l) = suc (bits l)
  last : List Bool → Bool
  last []          = false
  last (b ∷ [])    = b
  last (_ ∷ c ∷ l) = last (c ∷ l)
  last-++ : (p : List Bool) → last (p ++ (true ∷ [])) ≡ true
  last-++ []          = refl
  last-++ (_ ∷ [])    = refl
  last-++ (_ ∷ c ∷ p) = last-++ (c ∷ p)
  outside : below (right []) ∋ behind (L ∷ L ∷ []) (right []) → ⊥
  outside (p , e) = subst (λ { false → ⊤ ; true → ⊥ }) (trans (cong last e) (last-++ p)) tt

------------------------------------------------------------------------
-- 2. The turns the other way round. Freshness doesn't notice: a step that chooses at `s`
-- is fresh for ANY call further inside. The unfolding does.

crossed : Turns
crossed = L ∷ R ∷ []

fresh-though-crossed : (s : Supply) → at s ⊆ beside crossed s
fresh-though-crossed s i = inl

not-unfolded : Unfolds (matching (∅ ▸ nat) upToᴸ here) (path crossed ++_) (λ _ _ → zeroᴸ)
                 (λ s γ → choiceOf nat (ident s) (sucᴸ (valueᴸ (there here) γ)) (valueᴸ here γ)) → ⊥
not-unfolded u = subst (λ { (choice _ _ (choice (false ∷ _) _ _)) → ⊤ ; _ → ⊥ })
  (cong observeNat (Unfolds.at-suc u [] (sucᴸ zeroᴸ) (tt , zeroᴸ))) tt

------------------------------------------------------------------------
-- 3. A step that chooses at the root of its recursive call

-- No turns make this fresh.
root-refused : (t : Turns) (s : Supply) → at (path t ++ s) ⊆ beside t s → ⊥
root-refused t s into = fresh-path t s _ (own _) (into _ refl)

-- `ends` chooses in both arms. In `rootedᴸ` the step uses the identity `left (right s)`.
rootedᴸ : Supply → Natᴸ → Natᴸ
rootedᴸ s zeroᴸ           = choiceᴺ (ident s) zeroᴸ (sucᴸ zeroᴸ)
rootedᴸ s (sucᴸ n)        = choiceᴺ (ident (left (right s))) (sucᴸ (sucᴸ zeroᴸ)) (rootedᴸ (left (right s)) n)
rootedᴸ s (choiceᴺ i l r) = choiceᴺ i (rootedᴸ s l) (rootedᴸ s r)
rootedᴸ s failᴺ           = failᴺ

_ : results (call endsᴱ (ε ▹ sucᵉ zeroᵉ)) ≡ 2 ∷ 0 ∷ 1 ∷ []
_ = refl
_ : found (endsᴸ [] (sucᴸ zeroᴸ)) 2 ≡ outcome (2 ∷ 0 ∷ 1 ∷ []) exhausted
_ = refl
-- The search ends, and 0 is lost: going right for the step decides the next choice too.
_ : found (rootedᴸ [] (sucᴸ zeroᴸ)) 2 ≡ outcome (2 ∷ 1 ∷ []) exhausted
_ = refl

-- So no certificate exists, whatever regions it names.
no-rooted : Translates {∅ ▸ nat} {nat} endsᴱ rootedᴸ → ⊥
no-rooted t = absent (from (exact 2 [] (observeNat (rootedᴸ [] (sucᴸ zeroᴸ))) tt) (to (closed-correct (λ _ → rootedᴸ [] (sucᴸ zeroᴸ)) called 0) in-source))
  where
  called : Tr ∅ nat (call endsᴱ (ε ▹ sucᵉ zeroᵉ)) (λ _ → rootedᴸ [] (sucᴸ zeroᴸ)) _
  called = callᵗ (λ _ → refl) (_▹ᵗ_ {apart = λ i ()} εᵗ (sucᵗ (λ _ → refl) (zeroᵗ λ _ → refl))) (t []) λ { i (inl ()) ; i (inr ()) }
  in-source : _yields_ {nat} (call endsᴱ (ε ▹ sucᵉ zeroᵉ)) 0
  in-source = to (results≅ (call endsᴱ (ε ▹ sucᵉ zeroᵉ)) 0) (inr (inl refl))
  absent : 0 ∈ (2 ∷ 1 ∷ []) → ⊥
  absent (inl e)       = zero≢two (sym e)
  absent (inr (inl e)) = zero≢one (sym e)

-- rec⁺ is stricter than recᵗ here. It lets the arm for zero choose anywhere below `s`. If
-- that arm chooses nothing, the same fault does no harm: a step uses the root of the
-- next place, and the next step the root of the one after. recᵗ accepts this, with
-- `below (left (right s))` as the room of the whole recursion at `s`.
shiftedDownᴸ : Supply → Natᴸ → Natᴸ
shiftedDownᴸ s zeroᴸ           = zeroᴸ
shiftedDownᴸ s (sucᴸ n)        = choiceᴺ (ident (left (right s))) (sucᴸ n) (shiftedDownᴸ (left (right s)) n)
shiftedDownᴸ s (choiceᴺ i l r) = choiceᴺ i (shiftedDownᴸ s l) (shiftedDownᴸ s r)
shiftedDownᴸ s failᴺ           = failᴺ

shiftedDownᵗ : Translates {∅ ▸ nat} {nat} upToᴱ shiftedDownᴸ
shiftedDownᵗ s = inᵗ (λ { i (inl ()) ; i (inr a) → follow-in to-call s i a })
  (recᵗ {F = matching (∅ ▸ nat) shiftedDownᴸ here} (path to-call ++_) s (λ _ → refl)
    record { at-zero = λ _ _ → refl ; at-suc = λ _ _ _ → refl ; at-choice = λ _ _ _ _ _ → refl ; at-fail = λ _ _ → refl }
    (varᵗ here λ _ → refl) (λ s → zeroᵗ λ _ → refl)
    (λ s → inᵗ (λ { i (inl e) → e ; i (inr (inl ())) ; i (inr (inr ())) })
      (choiceᵗ (ident (follow to-call s)) (λ _ → refl) (sucᵗ (λ _ → refl) (varᵗ (there here) λ _ → refl)) (varᵗ here λ _ → refl) (λ i _ ()) (λ i _ ())))
    record { zero-in = λ s i () ; step-in = λ { s i refl → own (follow to-call s) }
           ; next-in = λ s → follow-in to-call (follow to-call s)
           ; fresh   = λ { s i a refl → fresh to-call (follow to-call s) i a (inl refl) } }
    λ i ())
  where
  to-call : Turns
  to-call = R ∷ L ∷ []

------------------------------------------------------------------------
-- 4. One value used twice, and two draws at one place

-- Two calls at ONE place are one value, so this program translates `shared`, whose source binds the result.
calledTwiceᴸ : Supply → Natᴸ → Natᴸ
calledTwiceᴸ s zeroᴸ           = coinᴸ (left s)
calledTwiceᴸ s (sucᴸ n)        = (left (right s) +ᴸ calledTwiceᴸ (left (left s)) n) (calledTwiceᴸ (left (left s)) n)
calledTwiceᴸ s (choiceᴺ i l r) = choiceᴺ i (calledTwiceᴸ s l) (calledTwiceᴸ s r)
calledTwiceᴸ s failᴺ           = failᴺ

calledTwiceᵗ : Translates {∅ ▸ nat} {nat} sharedᴱ calledTwiceᴸ
calledTwiceᵗ = recursion calledTwiceᴸ here (λ s → call⁺ s (no-args⁺ (right s)) (coinᵗ (left s))) shared-step (unfolds calledTwiceᴸ)

-- The same shape is wrong for a source that draws twice. `sharedCoinᴸ` adds the coin at one place to itself.
one-place : sharedCoinᴸ [] ≡ (left (right []) +ᴸ coinᴸ (left (left []))) (coinᴸ (left (left [])))
one-place = refl

_ : results sharedCoinᴱ ≡ 0 ∷ 2 ∷ []
_ = refl
_ : results freshCoinsᴱ ≡ 0 ∷ 1 ∷ 1 ∷ 2 ∷ []
_ = refl

one-place-isn't-two-draws : Translates {∅} {nat} freshCoinsᴱ sharedCoinᴸ → ⊥
one-place-isn't-two-draws t = absent (from (exact 2 [] (observeNat (sharedCoinᴸ [])) tt)
  (to (closed-correct sharedCoinᴸ (t []) 1) (to (results≅ freshCoinsᴱ 1) (inr (inl refl)))))
  where
  absent : 1 ∈ (0 ∷ 2 ∷ []) → ⊥
  absent (inl e)       = zero≢one e
  absent (inr (inl e)) = one≢two (sym e)

------------------------------------------------------------------------
-- 5. Answers written by hand

private
  numᴸ : Nat → Natᴸ
  numᴸ zero    = zeroᴸ
  numᴸ (suc n) = sucᴸ (numᴸ n)

_ : found (tallyᴸ [] (numᴸ 2)) 2 ≡ outcome (0 ∷ 1 ∷ 1 ∷ 2 ∷ []) exhausted
_ = refl
_ : found (mixedᴸ [] (numᴸ 1)) 2 ≡ outcome (0 ∷ 1 ∷ 2 ∷ 3 ∷ []) exhausted
_ = refl
_ : found (spreadᴸ [] (numᴸ 5) (numᴸ 1)) 2 ≡ outcome (6 ∷ 5 ∷ 6 ∷ []) exhausted
_ = refl
