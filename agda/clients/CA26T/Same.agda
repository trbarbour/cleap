{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26T: one block under different earlier decisions. If they decide the same keys, then the
-- block has the same number of solutions under each of them, or none. Which bits were decided
-- doesn't matter. The number is 2 to the free classes that no decided position depends on.
module CA26T.Same where

open import Kics.Base
open import Kics.Bag using (Dec ; yes ; no ; Discrete ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (Decisions ; decided)
open import CA13H.Language using (Val)
import CA13H.Language as S
open import CA13H.Store using (Store)
open import CA13H.Enumerate using (listed ; listed?)
open import CA14C.Program
open import CA15A.Solve using (by-store ; in-order ; store)
open import CA15A.Translate using (age ; row ; look-row)
open import CA15B.Count using (tally ; tally-map ; tally-same ; twice^)
open import CA15C.Finite using (size ; val-discrete)
open import CA15D.Rows using (read)
open import CA18D.Word using (consistent ; presets ; preset ; aliases ; shut) renaming (known to is-known)
open import CA19B.Told using (told ; told-right ; satisfies-++ ; solved)
open import CA21J.Tuples using (Selection ; picked)
open import CA24K.Classes using (as-row)
open import CA24K.Image using (image ; as-row-read)
open import CA26T.Fibre
open import CA26T.Prefixes

private
  two : (f : Bool → Bool → Bool) {a a′ b b′ : Bool} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
  two f refl refl = refl

------------------------------------------------------------------------
-- 1. The positions with a decided key, and their bits

wanted : (n : Nat) → Decisions → Keys n → Bits n
wanted zero    δ _        = tt
wanted (suc n) δ (i , is) = or-false (decided i δ) , wanted n δ is
  where
  or-false : Maybe Bool → Bool
  or-false (just c) = c
  or-false nothing  = false

add-bit : {j : Nat} (b : Bool) → Bool → Val j → Val (if-one b j)
add-bit true  c v = v , c
add-bit false c v = v

bits-of : (n : Nat) (f : Bits n) → Bits n → Val (ones n f)
bits-of zero    _       _       = tt
bits-of (suc n) (b , f) (c , w) = add-bit b c (bits-of n f w)

private
  known-pair : (j : Nat) (u v : Val j) (a b : Bool) → is (suc j) (v , b) (u , a) ≡ (same-bit b a && is j v u)
  known-pair j u v a b with val-discrete j u v
  known-pair j u v true  true  | yes _ = refl
  known-pair j u v true  false | yes _ = refl
  known-pair j u v false true  | yes _ = refl
  known-pair j u v false false | yes _ = refl
  known-pair j u v true  true  | no _  = refl
  known-pair j u v true  false | no _  = refl
  known-pair j u v false true  | no _  = refl
  known-pair j u v false false | no _  = refl

  -- The presets hold of a row if its decided positions show the decided bits.
  presets-tuple : (n : Nat) {m : Nat} (δ : Decisions) (ks : Keys n) (at : Var n → Var m) (ω : Val m) (ρ : Bits n)
                → ((x : Var n) → S.look m ω (age m (at x)) ≡ look n ρ x)
                → presets n δ ks ρ ≡ is (ones n (marks n δ ks)) (bits-of n (marks n δ ks) (wanted n δ ks)) (picked m _ (names n at (marks n δ ks)) ω)
  presets-tuple zero    δ _        at ω _       e = refl
  presets-tuple (suc n) δ (i , is) at ω (b , ρ) e with decided i δ | presets-tuple n δ is (λ x → at (inr x)) ω ρ (λ x → e (inr x))
  ... | nothing | h = h
  ... | just c  | h = trans (two _&&_ (cong (same-bit c) (sym (e (inl tt)))) h) (sym (known-pair _ _ _ _ c))

------------------------------------------------------------------------
-- 2. The solutions under decisions are those without any that show the decided bits.

private
  size-select : {A : Set} (p : A → Bool) (xs : List A) → size (select p xs) ≡ tally p xs
  size-select p []       = refl
  size-select p (x ∷ xs) with p x
  ... | true  = cong suc (size-select p xs)
  ... | false = size-select p xs

  tally-select : {A : Set} (p q : A → Bool) (xs : List A) → tally p (select q xs) ≡ tally (λ x → p x && q x) xs
  tally-select p q []       = refl
  tally-select p q (x ∷ xs) with q x | p x in e
  ... | true  | true  rewrite e = cong suc (tally-select p q xs)
  ... | true  | false rewrite e = tally-select p q xs
  ... | false | true  = tally-select p q xs
  ... | false | false = tally-select p q xs

  no-presets : (n : Nat) (ks : Keys n) (ρ : Bits n) → presets n [] ks ρ ≡ true
  no-presets zero    _        _       = refl
  no-presets (suc n) (i , is) (b , ρ) = no-presets n is ρ

  &&-assoc : (a b c : Bool) → ((a && b) && c) ≡ (a && (b && c))
  &&-assoc true  b c = refl
  &&-assoc false b c = refl

module _ (n : Nat) (ks : Keys n) (gs : Guards n) where

  under : (δ : Decisions) → size (solved n δ ks gs) ≡ tally (presets n δ ks) (solved n [] ks gs)
  under δ = trans (cong size (in-order n (told n δ ks ++ gs))) (trans (size-select _ (rows n)) (trans
    (tally-same _ _ (rows n) λ {ρ} _ → trans (means δ ρ) (trans (&&-assoc (presets n δ ks ρ) (aliases n ks ρ) (satisfies n gs ρ))
      (cong (presets n δ ks ρ &&_) (sym (trans (means [] ρ) (cong (λ b → (b && aliases n ks ρ) && satisfies n gs ρ) (no-presets n ks ρ)))))))
    (trans (sym (tally-select (presets n δ ks) (satisfies n (told n [] ks ++ gs)) (rows n))) (cong (tally (presets n δ ks)) (sym (in-order n (told n [] ks ++ gs)))))))
    where
    means : (δ : Decisions) (ρ : Bits n) → satisfies n (told n δ ks ++ gs) ρ ≡ (consistent n δ ks ρ && satisfies n gs ρ)
    means δ ρ = trans (satisfies-++ n (told n δ ks) gs ρ) (cong (_&& satisfies n gs ρ) (told-right n δ ks ρ))

  each-fibre : Bits n → Nat
  each-fibre f = twice^ (left-open n ks gs f (store n (told n [] ks ++ gs)))

  private
    found : {A : Set} → Discrete A → (a : A) (xs : List A) → (a ∈ xs) ⊎ (a ∈ xs → ⊥)
    found d a []       = inr λ ()
    found d a (x ∷ xs) = here (d x a) (found d a xs)
      where
      here : Dec (x ≡ a) → (a ∈ xs) ⊎ (a ∈ xs → ⊥) → (a ∈ (x ∷ xs)) ⊎ (a ∈ (x ∷ xs) → ⊥)
      here (yes e) _       = inl (inl e)
      here (no _)  (inl m) = inl (inr m)
      here (no f)  (inr g) = inr λ { (inl e) → f e ; (inr m) → g m }

  -- None, or as many as for all other bits of the same keys
  none-or-all : (δ : Decisions) → (size (solved n δ ks gs) ≡ 0) ⊎ (size (solved n δ ks gs) ≡ each-fibre (marks n δ ks))
  none-or-all δ = by (store n (told n [] ks ++ gs)) refl
    where
    f = marks n δ ks
    v = bits-of n f (wanted n δ ks)
    s = names n (λ x → x) f
    r = as-row n (ones n f) s
    by : (σ? : Maybe (Store n)) → store n (told n [] ks ++ gs) ≡ σ? → (size (solved n δ ks gs) ≡ 0) ⊎ (size (solved n δ ks gs) ≡ twice^ (left-open n ks gs f σ?))
    by nothing  e = inl (trans (under δ) (cong (λ σ? → tally (presets n δ ks) (map (row n) (listed? n σ?))) e))
    by (just σ) e = side (found (val-discrete (ones n f)) v (image n (ones n f) σ r))
      where
      is-fibre : size (solved n δ ks gs) ≡ fibre n (ones n f) σ r v
      is-fibre = trans (under δ) (trans (cong (λ σ? → tally (presets n δ ks) (map (row n) (listed? n σ?))) e)
        (trans (map-tally (listed n σ)) (tally-same _ _ (listed n σ) λ {ω} _ →
          trans (presets-tuple n δ ks (λ x → x) ω (row n ω) (λ x → sym (look-row n ω x))) (cong (is (ones n f) v) (sym (as-row-read n (ones n f) s ω))))))
        where
        map-tally : (xs : List (Val n)) → tally (presets n δ ks) (map (row n) xs) ≡ tally (λ ω → presets n δ ks (row n ω)) xs
        map-tally []       = refl
        map-tally (ω ∷ xs) with presets n δ ks (row n ω)
        ... | true  = cong suc (map-tally xs)
        ... | false = map-tally xs
      side : (v ∈ image n (ones n f) σ r) ⊎ (v ∈ image n (ones n f) σ r → ⊥) → (size (solved n δ ks gs) ≡ 0) ⊎ (size (solved n δ ks gs) ≡ twice^ (left-open n ks gs f (just σ)))
      side (inl m) = inr (trans is-fibre (uniform n (ones n f) σ r v m))
      side (inr o) = inl (trans is-fibre (impossible n (ones n f) σ r v o))

  -- Decisions about the same keys leave equally many solutions, if they leave any.
  same-keys : (δ ε : Decisions) → ((x : Var n) → look n (marks n δ ks) x ≡ look n (marks n ε ks) x)
            → (size (solved n δ ks gs) ≡ 0 → ⊥) → (size (solved n ε ks gs) ≡ 0 → ⊥) → size (solved n δ ks gs) ≡ size (solved n ε ks gs)
  same-keys δ ε e a b with none-or-all δ | none-or-all ε
  ... | inl z | _     = ⊥-elim (a z)
  ... | inr p | inl z = ⊥-elim (b z)
  ... | inr p | inr q = trans p (trans (cong each-fibre (same-row n _ _ e)) (sym q))
    where
    same-row : (n : Nat) (f g : Bits n) → ((x : Var n) → look n f x ≡ look n g x) → f ≡ g
    same-row zero    _       _       e = refl
    same-row (suc n) (b , f) (c , g) e = pair (e (inl tt)) (same-row n f g λ x → e (inr x))
      where
      pair : {f g : Bits n} {b c : Bool} → b ≡ c → f ≡ g → _≡_ {A = Bits (suc n)} (b , f) (c , g)
      pair refl refl = refl
