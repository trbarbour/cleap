{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26M, the criterion applied to generated programs, for numbers that are variables. The
-- caller gives numbers without choices. In `captured` and `early` the shared draws come first. In
-- `triangle` there are no others, and then each success has a record of its own.
module CA26M.Certified where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime
open import Kics.Supplies using (Below ; _occurs-in_)
open import Kics.Types
open import Kics.Examples using (upToᴱ ; upToᴸ)
open import Link.Places
open import Link.Read using (Lifted ; Inside ; insideᴺ)
open import Link.Translate
open import Link.Derive using (derive)
open import Meaning.Demand hiding (join)
open import Search.Programs using (numᴸ)
open import Translated using (upToᵗ)
open import CA10F.Workload using (triangle ; triangleᴸ ; triangleᴱ ; loose ; looseᴱ)
open import CA10F.Linked using (triangleᵗ)
open import CA21N.Programs using (beside ; besideᴱ ; besideᴸ ; captured ; capturedᴸ ; capturedᴱ)
open import CA21N.Certified using (known ; besideᵗ ; capturedᵗ ; no-key-in ; Still)
open import CA21N.Split using (split ; observed-key)
open import CA24N.Reach using (size)
open import CA26M.Count
open Numbers using (≤-plus ; size-++)
open import CA26M.Order
open import CA26M.Forecast
open import CA26M.Programs

earlyᵗ : TranslatesFor ours early
earlyᵗ = derive known ours early

lateᵗ : TranslatesFor ours late
lateᵗ = derive known ours late

------------------------------------------------------------------------
-- What is read off the terms. CA21N's check says no to all of them: a key is shared.

on-numbers : {Γ : Ctx} {τ : Ty} → Exp Γ τ → Forecast
on-numbers {Γ} e = forecast e (all-still ∅ Γ)

says-captured : on-numbers capturedᴱ ≡ shared-first
says-captured = refl

says-early : on-numbers earlyᴱ ≡ shared-first
says-early = refl

says-triangle : on-numbers triangleᴱ ≡ shared-only
says-triangle = refl

says-late : on-numbers lateᴱ ≡ unknown
says-late = refl

says-under-suc : on-numbers under-sucᴱ ≡ unknown
says-under-suc = refl

says-not-at-front : on-numbers not-at-frontᴱ ≡ unknown
says-not-at-front = refl

all-share : (split 0 capturedᴱ (Still (∅ ▸ nat)) ≡ false) × (split 0 earlyᴱ (Still (∅ ▸ nat)) ≡ false) × (split 0 triangleᴱ (Still (∅ ▸ nat)) ≡ false)
          × (split 0 lateᴱ (Still (∅ ▸ nat)) ≡ false) × (split 0 under-sucᴱ (Still (∅ ▸ nat)) ≡ false) × (split 0 not-at-frontᴱ (Still (∅ ▸ nat)) ≡ false)
all-share = refl , refl , refl , refl , refl , refl

------------------------------------------------------------------------
-- What follows for the programs, for each number

num-flat : (n : Nat) → Flat (numᴸ n)
num-flat n = no-key-flat (numᴸ n) (no-key-in n)

one-number : {e : Exp (∅ ▸ nat) (nat ⊗ nat)} {f : Supply → Natᴸ → Pairᴸ} → Translates {∅ ▸ nat} e f → Says (on-numbers e) → (s : Supply) (n : Nat) → Foreseen (f s (numᴸ n))
one-number t says s n = foreseen (t s) (all-still ∅ (∅ ▸ nat)) (tt , numᴸ n)
  (tt , Outer.good (λ i o → no-key-in n i o) (λ _ → num-flat n) tt) (λ { i (inl ()) ; i (inr o) _ → no-key-in n i o }) says

captured-foreseen : (s : Supply) (n : Nat) → Foreseen (capturedᴸ s (numᴸ n))
captured-foreseen = one-number capturedᵗ tt

early-foreseen : (s : Supply) (n : Nat) → Foreseen (earlyᴸ s (numᴸ n))
early-foreseen = one-number earlyᵗ tt

triangle-foreseen : (s : Supply) (n : Nat) → Foreseen (triangleᴸ s (numᴸ n))
triangle-foreseen = one-number triangleᵗ tt

------------------------------------------------------------------------
-- `captured` for each number but 0. The first way through the shared draws takes one unit of fuel,
-- and the first two successes below it two more. With 3 units or more a record serves twice,
-- whatever keys of the second field are noted down.

numeral : (n : Nat) → observeNat (numᴸ n) ≡ ret n
numeral zero    = refl
numeral (suc n) = cong (λ t → t >>=ᵀ λ x → ret (suc x)) (numeral n)

-- One unit of fuel brings a success, and one more brings two if there are two.
one-more : (n f : Nat) (δ : Decisions) → successes f δ (observeNat (numᴸ n)) ≡ 1
one-more n f δ = cong (successes f δ) (numeral n)

upTo-one : (s : Supply) (k f : Nat) (δ : Decisions) → 1 ≤ successes (suc f) δ (observeNat (upToᴸ s (numᴸ k)))
upTo-one s zero    f δ = tt
upTo-one s (suc k) f δ = by (decided (ident s) δ)
  where
  l = observeNat (numᴸ (suc k))
  r = observeNat (upToᴸ (left (right s)) (numᴸ k))
  by : (d : Maybe Bool) → 1 ≤ size (answers (searchC d (suc f) δ (ident s) l r))
  by (just false) = subst (1 ≤_) (sym (one-more (suc k) (suc f) δ)) tt
  by (just true)  = upTo-one (left (right s)) k f δ
  by nothing      = subst (1 ≤_) (sym (size-++ (answers (search f ((ident s , false) ∷ δ) l)) (answers (search f ((ident s , true) ∷ δ) r))))
    (subst (λ a → 1 ≤ a + successes f ((ident s , true) ∷ δ) r) (sym (one-more (suc k) f ((ident s , false) ∷ δ))) tt)

upTo-two : (s : Supply) (k f : Nat) (δ : Decisions) → decided (ident s) δ ≡ nothing → 2 ≤ successes (2 + f) δ (observeNat (upToᴸ s (numᴸ (suc k))))
upTo-two s k f δ open-key = subst (λ d → 2 ≤ size (answers (searchC d (2 + f) δ (ident s) l r))) (sym open-key)
  (subst (2 ≤_) (sym (size-++ (answers (search (suc f) ((ident s , false) ∷ δ) l)) (answers (search (suc f) ((ident s , true) ∷ δ) r))))
    (≤-plus 1 (successes (suc f) ((ident s , false) ∷ δ) l) 1 (successes (suc f) ((ident s , true) ∷ δ) r)
      (subst (1 ≤_) (sym (one-more (suc k) (suc f) ((ident s , false) ∷ δ))) tt) (upTo-one (left (right s)) k f ((ident s , true) ∷ δ))))
  where
  l = observeNat (numᴸ (suc k))
  r = observeNat (upToᴸ (left (right s)) (numᴸ k))

captured-reuse : (noted : ID → Bool) (k m : Nat) → let f = captured-foreseen (left []) (suc k) in Tight noted (Foreseen.field₂ f)
               → suc (records noted (3 + m) [] (observeNat (Foreseen.field₁ f))) ≤ successes (3 + m) [] (observeNat (Foreseen.field₁ f))
captured-reuse noted k m tight = two-below noted (3 + m) [] (led-over noted (Foreseen.field₂ f) tight (Foreseen.is-led f)) (inl (two k))
  where
  f = captured-foreseen (left []) (suc k)
  shared own-draw : Supply
  shared   = left (left (right (left [])))
  own-draw = left (left (left (left [])))
  two : (k : Nat) → 2 ≤ successes (2 + m) ((ident shared , false) ∷ []) (observeNat (upToᴸ own-draw (numᴸ (suc k))))
  two k = upTo-two own-draw k m ((ident shared , false) ∷ []) refl

------------------------------------------------------------------------
-- `triangle` for each number. The second field begins with all the draws of the first, so each
-- success makes a record that serves once. To know that a key is shared isn't enough.

top-inside : {Q : ID → Set} {s : Tree ⊤} {t : Natᴸ} → Led Q s t → (i : ID) → i occurs-in s → i occurs-in observeNat t
top-inside (then no)   i ()
top-inside (first p q) i (inl e)       = inl e
top-inside (first p q) i (inr (inl o)) = inr (inl (top-inside p i o))
top-inside (first p q) i (inr (inr o)) = inr (inr (top-inside q i o))
top-inside failed      i ()

inside-top : (t : Natᴸ) → Flat t → (i : ID) → insideᴺ i t → i occurs-in tops t
inside-top (sucᴸ t)        f       i o             = ⊥-elim (f i o)
inside-top (choiceᴺ j l r) f       i (inl e)       = inl e
inside-top (choiceᴺ j l r) (f , g) i (inr (inl o)) = inr (inl (inside-top l f i o))
inside-top (choiceᴺ j l r) (f , g) i (inr (inr o)) = inr (inr (inside-top r g i o))

-- For all numbers that hold nothing but choices, and all fields that begin with these choices
each-its-own : (x y : Natᴸ) → Flat x → {Q : ID → Set} → Led Q (tops x) y → (noted : ID → Bool) → ((i : ID) → i occurs-in observeNat y → noted i ≡ true)
             → (n : Nat) (δ : Decisions) → records noted n δ (observeNat x) ≡ successes n δ (observeNat x)
each-its-own x y f led noted all n δ = no-reuse noted n δ (observeNat x) λ i o → all i (top-inside led i (inside-top x f i (observed-key i x o)))

upTo-flat : (s : Supply) (x : Natᴸ) → Flat x → Flat (upToᴸ s x)
upTo-flat s x f = Outer.flats (upToᵗ s) (λ i a → tt) (tt , shape any true nothing) (tt , x) (tt , Outer.good (λ i o → tt) (λ _ → f) tt) refl

upTo-led : (s : Supply) (x : Natᴸ) → Flat x → Led (λ _ → ⊤) (tops x) (upToᴸ s x)
upTo-led s x f = fst (Means.leads {∅ ▸ nat} (tt , x) (λ _ → ⊤) (upToᵗ s) (λ i a → tt) (tt , shape any true (just here)) (tt , x)
  (tt , Means.good (λ i o → tt) (λ _ → f) (flat-led (λ _ → ⊤) x f , f)))

triangle-no-reuse : (n fuel : Nat) (δ : Decisions) (noted : ID → Bool) → let f = triangle-foreseen (left []) n in
                    ((i : ID) → i occurs-in observeNat (Foreseen.field₂ f) → noted i ≡ true)
                  → records noted fuel δ (observeNat (Foreseen.field₁ f)) ≡ successes fuel δ (observeNat (Foreseen.field₁ f))
triangle-no-reuse n fuel δ noted all = each-its-own _ _ (upTo-flat _ (numᴸ n) (num-flat n)) (upTo-led _ _ (upTo-flat _ (numᴸ n) (num-flat n))) noted all fuel δ
