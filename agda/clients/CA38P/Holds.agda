{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38P: the three statements hold of the landed code. This module still takes the private definitions from CA37A.Hidden and CA37Q.Hidden. If the
-- statements stood beside the landed functions, it wouldn't be needed (`ca38p/copies.py`).
module CA38P.Holds where

open import Agda.Builtin.Nat using (_-_; _==_)
open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime using (_≤_)
open import CA34A.Asked using (Question; x-is; y-below-x) renaming (Said to Answers)
open import CA35B.Depths using (keeps)
open import CA35B.Language
open import CA36A.Select
open import CA36A.Wider
open import CA37A.Hidden
open import CA37A.Lists using (every≡)
open import CA37Q.Hidden
open import CA38P.Statements

------------------------------------------------------------------------
-- 1. `names?`

private
  say-is : (q : Nat → Question) (f : Nat → Maybe Bool) (n : Nat) (l : Answers) → say q f n l ≡ answers q f n l
  say-is q f zero    l = refl
  say-is q f (suc n) l = step (f n) (say-is q f n l)
    where
    one-step : Maybe Bool → Answers → Answers
    one-step a m = say (λ _ → q n) (λ _ → a) 1 m
    same-step : (a : Maybe Bool) (m : Answers) → one-step a m ≡ in-front-of (q n) a m
    same-step nothing      m = refl
    same-step (just false) m = refl
    same-step (just true)  m = refl
    step : (a : Maybe Bool) {m m′ : Answers} → m ≡ m′ → one-step a m ≡ in-front-of (q n) a m′
    step a {m} e = trans (same-step a m) (cong (in-front-of (q n) a) e)

  list-is : (H : Condition) (b : Nat) → best-list H b ≡ proposed-list H b
  list-is H b = trans (say-is (λ k → x-is (b - k)) (about-first H b) b _) (cong (answers (λ k → x-is (b - k)) (about-first H b) b) (say-is y-below-x (about-second H b) b []))

  same-is : (a c : Bool) → same? a c ≡ equal? a c
  same-is true  c = refl
  same-is false c = refl

  passes-is : (H : Condition) (b : Nat) → tested H b ≡ passes H b
  passes-is H b = every≡ b λ x x≤ → every≡ x λ y _ → trans (same-is (said x y) (H x y)) (cong (λ a → equal? a (H x y)) (same-as-best H b x y x≤))
    where
    said : Nat → Nat → Bool
    said x y = keeps (about-x (best-list H b) b) b (b - x) && keeps (about-y (best-list H b)) x (x - y)

  result : (H : Condition) (b : Nat) (a : Bool) (e : tested H b ≡ a) → listed (settling H b a e) ≡ if-it-passes H b a
  result H b true  e = cong just (list-is H b)
  result H b false e = refl

names-hold : (H : Condition) (b : Nat) → Names-found H b
names-hold H b = trans (result H b (tested H b) refl) (cong (if-it-passes H b) (passes-is H b))

------------------------------------------------------------------------
-- 2. `from-plan`

private
  taken : {l r : Request} {b : Nat} → Σ (Plan r b) Works ⊎ None-of l r b → Maybe Pair-and-names
  taken {r = r} {b} (inl p) = planned {r} {b} (inl p)
  taken             (inr _) = nothing

  tries : (l r : Request) (b : Nat) (un : No-names (meant r) b) (h : (a : Statement) → a ∈ l → a ∈ r) → taken (try l r b un h) ≡ first-exclusion r b l
  tries []                 r b un h = refl
  tries (x-equals k ∷ l)   r b un h with try l r b un (λ a i → h a (inr i)) | tries l r b un (λ a i → h a (inr i))
  ... | inl _ | e = e
  ... | inr _ | e = e
  tries (x-differs k ∷ l)  r b un h with try l r b un (λ a i → h a (inr i)) | tries l r b un (λ a i → h a (inr i))
  ... | inl _ | e = e
  ... | inr _ | e = e
  tries (y-equals k ∷ l)   r b un h with try l r b un (λ a i → h a (inr i)) | tries l r b un (λ a i → h a (inr i))
  ... | inl _ | e = e
  ... | inr _ | e = e
  tries (y-differs k ∷ l)  r b un h with try l r b un (λ a i → h a (inr i)) | tries l r b un (λ a i → h a (inr i))
  ... | inl _ | e = e
  ... | inr _ | e = e
  tries (y-less k ∷ l)     r b un h with try l r b un (λ a i → h a (inr i)) | tries l r b un (λ a i → h a (inr i))
  ... | inl _ | e = e
  ... | inr _ | e = e
  tries (y-not-less k ∷ l) r b un h with try l r b un (λ a i → h a (inr i)) | tries l r b un (λ a i → h a (inr i))
  ... | inl _ | e = e
  ... | inr _ | e = e
  tries (not-both u v ∷ l) r b un h with names? (meant (without u v r)) b
  ... | inl n = refl
  ... | inr k with try l r b un (λ a i → h a (inr i)) | tries l r b un (λ a i → h a (inr i))
  ...   | inl _ | e = e
  ...   | inr _ | e = e

guard-holds : (r : Request) (b : Nat) → Guard-found r b
guard-holds r b un with try r r b un (λ a i → i) | tries r r b un (λ a i → i)
... | inl _ | e = e
... | inr _ | e = e

------------------------------------------------------------------------
-- 3. `decide`

private
  module _ (H : Condition) (b : Nat) where

    found : {P : Set} → Single H b ⊎ P → Maybe Pair-and-names
    found (inl (single-guard u v _ _ n)) = just (u , v , list n)
    found (inr _)                        = nothing

    at-pair : (u v : Nat) (u≤ : u ≤ b) (v≤ : v ≤ u) → found (try-pair H b u v u≤ v≤) ≡ if-unwanted H b u v (H u v)
    at-pair u v u≤ v≤ = by (H u v) refl
      where
      with-names : (e : H u v ≡ false) (n : Named (or-pair u v H) b ⊎ No-names (or-pair u v H) b) → found (by-named H b u v u≤ v≤ e n) ≡ at u v (listed n)
      with-names e (inl n) = refl
      with-names e (inr k) = refl
      by : (h : Bool) (e : H u v ≡ h) → found (by-value H b u v u≤ v≤ h e) ≡ if-unwanted H b u v h
      by true  e = refl
      by false e = with-names e (names? (or-pair u v H) b)

    first-is : {P : Nat → Set} (m : Nat) (h : (i : Nat) → i ≤ m → Single H b ⊎ P i) (k : Nat → Maybe Pair-and-names)
             → ((i : Nat) (i≤ : i ≤ m) → found (h i i≤) ≡ k i) → found (up-to m h) ≡ first-of m k
    first-is zero h k e with h 0 tt | e 0 tt
    ... | inl _ | d = d
    ... | inr _ | d = d
    first-is (suc m) h k e with h 0 tt | e 0 tt | up-to m (λ i i≤ → h (suc i) i≤) | first-is m (λ i i≤ → h (suc i) i≤) (λ i → k (suc i)) (λ i i≤ → e (suc i) i≤)
    ... | inl _ | d | _     | _ = cong (λ a → or-else a (first-of m λ i → k (suc i))) d
    ... | inr _ | d | inl _ | l = trans l (cong (λ a → or-else a (first-of m λ i → k (suc i))) d)
    ... | inr _ | d | inr _ | l = trans l (cong (λ a → or-else a (first-of m λ i → k (suc i))) d)

pair-holds : (H : Condition) (b : Nat) → Pair-found H b
pair-holds H b un with names? H b
... | inl n  = ⊥-elim (un _ _ (exact n))
... | inr un = trans (ends _) (first-is H b b _ _ λ u u≤ → first-is H b u _ _ λ v v≤ → at-pair H b u v u≤ v≤)
  where
  ends : (f : Single H b ⊎ None H b) → beside-it (outcome-of H b un f) ≡ found H b f
  ends (inl (single-guard _ _ _ _ _)) = refl
  ends (inr _)                        = refl

facts : Facts
facts = record { names-found = names-hold ; guard-found = guard-holds ; pair-found = pair-holds }
