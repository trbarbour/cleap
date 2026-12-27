{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19B, how the store learns of keys. CA15A's solver sees positions and conditions, and
-- no key. So the first position of a decided key gets that bit as a condition, and each later
-- position with that key gets a link to the first one. These are CA19A's conditions. With them the
-- solver lists CA18D's consistent models.
module CA19B.Told where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Contract using (≤-or-more ; at-fuel)
open import CA15A.Solve using (by-store ; in-order)
open import CA18D.Word
open import CA18D.Order using (consistent-models ; at-every-fuel ; select-cong ; select-swap)
open import CA19A.Compile using (added ; added-test)

private variable
  A : Set

------------------------------------------------------------------------
-- The conditions

-- The same condition behind one more position in front
later-term : {n : Nat} → Term n → Term (suc n)
later-term (bit b) = bit b
later-term (var x) = var (inr x)

later : {n : Nat} → Atom n → Atom (suc n)
later (s ≐ t) = later-term s ≐ later-term t
later (s ≠ t) = later-term s ≠ later-term t

first : {n : Nat} → Term (suc n)
first = var (inl tt)

told : (n : Nat) → Decisions → Keys n → Guards n
told = added

------------------------------------------------------------------------
-- They hold of a row exactly if it is consistent

private
  &&-assoc : (a b c : Bool) → ((a && b) && c) ≡ (a && (b && c))
  &&-assoc true  b c = refl
  &&-assoc false b c = refl

satisfies-++ : (n : Nat) (gs hs : Guards n) (ρ : Bits n) → satisfies n (gs ++ hs) ρ ≡ (satisfies n gs ρ && satisfies n hs ρ)
satisfies-++ n []       hs ρ = refl
satisfies-++ n (g ∷ gs) hs ρ = trans (cong (check n ρ g &&_) (satisfies-++ n gs hs ρ)) (sym (&&-assoc (check n ρ g) _ _))

told-right : (n : Nat) (δ : Decisions) (ks : Keys n) (ρ : Bits n) → satisfies n (told n δ ks) ρ ≡ consistent n δ ks ρ
told-right = added-test

------------------------------------------------------------------------
-- So the solver gives CA18D's list, and the search of a fixed word from the store

solved : (n : Nat) → Decisions → Keys n → Guards n → List (Bits n)
solved n δ ks gs = by-store n (told n δ ks ++ gs)

private
  select-both : (p q : A → Bool) (xs : List A) → select (λ x → p x && q x) xs ≡ select q (select p xs)
  select-both p q []       = refl
  select-both p q (x ∷ xs) with p x
  ... | true  = cong (keep-if (q x) x) (select-both p q xs)
  ... | false = select-both p q xs

solved-models : (n : Nat) (δ : Decisions) (ks : Keys n) (gs : Guards n) → solved n δ ks gs ≡ consistent-models n δ ks gs
solved-models n δ ks gs = trans (in-order n (told n δ ks ++ gs)) (trans
  (select-cong (λ ρ → trans (satisfies-++ n (told n δ ks) gs ρ) (cong (_&& satisfies n gs ρ) (told-right n δ ks ρ))) (rows n))
  (trans (select-both _ _ (rows n)) (select-swap _ _ (rows n))))

-- What a price allows: everything, or nothing and a cut
paid : Nat → Nat → List A → Outcome A
paid price f = at-fuel {n = price} {f} (≤-or-more price f)

fixed-word : (n f : Nat) (δ : Decisions) (ks : Keys n) (gs : Guards n) (g : Bits n → A)
           → search f δ (program n ks gs g) ≡ paid (need n δ ks) f (map g (solved n δ ks gs))
fixed-word n f δ ks gs g = trans (at-every-fuel n δ ks gs g f) (cong (λ ρs → paid (need n δ ks) f (map g ρs)) (sym (solved-models n δ ks gs)))
