{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26T, the theorems for a caller, for one block with any keys, earlier decisions and
-- guards, and any fuel. Each possible prefix has 2 to the same number of solutions. So CA25D's
-- direct number is CA25E's number of prefixes times that, and the k-th assignment is found by
-- skipping whole prefixes and then whole solutions.
module CA26T.Exact where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_ ; _*_)
open import Kics.Bag using (sym ; trans ; cong ; subst ; each ; to)
open import Kics.Runtime using (ID ; Decisions ; _≤_)
open import CA12D.Numbers using (+-suc)
open import CA23F.Numbers using (*-plus)
open import CA14C.Program
open import CA14C.Paths using (select-in)
import CA14C.Project as Pr
open import CA15A.Solve using (store)
open import CA15B.Count using (twice^)
open import CA15C.Finite using (size)
open import CA18D.Word using (need)
open import CA19B.Plan using (block)
open import CA19B.Table using (follow)
open import CA19B.Told using (told ; solved)
open import CA20C.Ends using (End ; halted ; ends)
open import CA21E.Fates using (two^)
open import CA22I.Bounds using (feasible ; some ; marked ; if-true ; Marked)
open import CA23F.Interval using (per-row)
open import CA25D.Direct using (solutions ; winners)
open import CA25D.Exact using (counts)
open import CA25E.Prefixes using (walk ; feasible-prefixes ; lower ; Weighted ; stopped-yes)
open import CA25E.Exact using (stopped-lower)
open import CA26T.Paid
open import CA26T.Prefixes
open import CA26T.Same using (none-or-all)

private variable
  A B P : Set

private
  two : {X Y Z : Set} (f : X → Y → Z) {a a′ : X} {b b′ : Y} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
  two f refl refl = refl

  doubled : (a : Nat) → a + a ≡ a * 2
  doubled zero    = refl
  doubled (suc a) = cong suc (trans (+-suc a a) (cong suc (doubled a)))

  power : (k : Nat) → twice^ k ≡ two^ k
  power zero    = refl
  power (suc k) = trans (two _+_ (power k) (power k)) (doubled (two^ k))

  size-++ : (xs ys : List A) → size (xs ++ ys) ≡ size xs + size ys
  size-++ []       ys = refl
  size-++ (x ∷ xs) ys = cong suc (size-++ xs ys)

  -- Lists of equal length, one after the other
  size-each : (h : P → List B) (s : Nat) (ps : List P) → ((p : P) → p ∈ ps → size (h p) ≡ s) → size (each ps h) ≡ size ps * s
  size-each h s []       e = refl
  size-each h s (p ∷ ps) e = trans (size-++ (h p) (each ps h)) (two _+_ (e p (inl refl)) (size-each h s ps λ q m → e q (inr m)))

  same-size : (xs : List A) → Pr.size xs ≡ size xs
  same-size []       = refl
  same-size (_ ∷ xs) = cong suc (same-size xs)

  *-assoc : (a b c : Nat) → (a * b) * c ≡ a * (b * c)
  *-assoc zero    b c = refl
  *-assoc (suc a) b c = trans (*-plus b (a * b) c) (cong (b * c +_) (*-assoc a b c))

  each-++ : (xs ys : List A) (h : A → List B) → each (xs ++ ys) h ≡ each xs h ++ each ys h
  each-++ []       ys h = refl
  each-++ (x ∷ xs) ys h = trans (cong (h x ++_) (each-++ xs ys h)) (sym (assoc (h x) (each xs h) (each ys h)))
    where
    assoc : (xs ys zs : List B) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
    assoc []       ys zs = refl
    assoc (x ∷ xs) ys zs = cong (x ∷_) (assoc xs ys zs)

  each-each : (h : P → List A) (k : A → List B) (ps : List P) → each (each ps h) k ≡ each ps λ p → each (h p) k
  each-each h k []       = refl
  each-each h k (p ∷ ps) = trans (each-++ (h p) (each ps h) k) (cong (each (h p) k ++_) (each-each h k ps))

------------------------------------------------------------------------
-- 1. Skipping, for any list whose entries stand for equally many rows

nth : List A → Nat → Maybe A
nth []       k       = nothing
nth (x ∷ xs) zero    = just x
nth (x ∷ xs) (suc k) = nth xs k

private
  in-first : (xs ys : List A) (k : Nat) → (k < size xs) ≡ true → nth (xs ++ ys) k ≡ nth xs k
  in-first []       ys zero    ()
  in-first []       ys (suc k) ()
  in-first (x ∷ xs) ys zero    e = refl
  in-first (x ∷ xs) ys (suc k) e = in-first xs ys k e

  in-later : (xs ys : List A) (k : Nat) → (k < size xs) ≡ false → nth (xs ++ ys) k ≡ nth ys (k - size xs)
  in-later []       ys zero    e = refl
  in-later []       ys (suc k) e = refl
  in-later (x ∷ xs) ys zero    ()
  in-later (x ∷ xs) ys (suc k) e = in-later xs ys k e

skip-exact : (h : P → List A) (s : Nat) (ps : List P) → ((p : P) → p ∈ ps → size (h p) ≡ s) → (k : Nat) → nth (each ps h) k ≡ in-it (prefix-of s ps k) λ p → nth (h p)
skip-exact h s []       e k = refl
skip-exact h s (p ∷ ps) e k = by (k < s) refl
  where
  z = e p (inl refl)
  by : (b : Bool) → (k < s) ≡ b → nth (h p ++ each ps h) k ≡ in-it (prefix-ofC b s p ps k) λ p → nth (h p)
  by true  l = in-first (h p) (each ps h) k (trans (cong (k <_) z) l)
  by false l = trans (in-later (h p) (each ps h) k (trans (cong (k <_) z) l)) (trans (cong (λ s → nth (each ps h) (k - s)) z) (skip-exact h s ps (λ q m → e q (inr m)) (k - s)))

------------------------------------------------------------------------
-- 2. Each possible prefix has equally many solutions.

private
  chosen : (φ : P → Bool) (ps : List P) (p : P) → p ∈ select φ ps → (p ∈ ps) × (φ p ≡ true)
  chosen φ ps p m = to (select-in φ ps p) m

  not-empty : (xs : List A) → some xs ≡ true → size xs ≡ 0 → ⊥
  not-empty []       () e
  not-empty (_ ∷ _)  s  ()

module _ (n : Nat) (ks : Keys n) (gs : Guards n) where

  uniform-prefixes : (f : Nat) (δ ε : Decisions) → ε ∈ possible n ks gs f δ → size (solved n ε ks gs) ≡ two^ (open-after n ks gs f δ)
  uniform-prefixes f δ ε m = by (none-or-all n ks gs ε)
    where
    store-of = store n (told n [] ks ++ gs)
    here = chosen (feasible n ks gs) (paid n f δ ks) ε m
    by : (size (solved n ε ks gs) ≡ 0) ⊎ _ → size (solved n ε ks gs) ≡ two^ (open-after n ks gs f δ)
    by (inl z) = ⊥-elim (not-empty (solved n ε ks gs) (snd here) z)
    by (inr s) = trans s (trans (power (left-open n ks gs (marks n ε ks) store-of)) (cong (λ ms → two^ (left-open n ks gs ms store-of)) (marks-cong n ε (one-paid n f δ ks) (same-keys-paid n f δ δ (λ _ → refl) ks ε (fst here)) ks)))

  -- Impossible prefixes have no solution, so they can be left out.
  possible-rows : (f : Nat) (δ : Decisions) → each (possible n ks gs f δ) (λ ε → solved n ε ks gs) ≡ solved n δ ks gs
  possible-rows f δ = trans (drop (paid n f δ ks)) (split-solved n f δ ks gs)
    where
    drop : (εs : List Decisions) → each (select (feasible n ks gs) εs) (λ ε → solved n ε ks gs) ≡ each εs (λ ε → solved n ε ks gs)
    drop []       = refl
    drop (ε ∷ εs) with solved n ε ks gs in e
    ... | []     = drop εs
    ... | x ∷ xs = two _++_ e (drop εs)

------------------------------------------------------------------------
-- 3. The two counts

  -- CA25D's direct number, from the prefixes
  direct-by-prefixes : (f : Nat) (δ : Decisions) → solutions n δ ks gs ≡ size (possible n ks gs f δ) * two^ (open-after n ks gs f δ)
  direct-by-prefixes f δ = trans (sym (counts n δ ks gs)) (trans (same-size (solved n δ ks gs)) (trans (cong size (sym (possible-rows f δ)))
    (size-each (λ ε → solved n ε ks gs) _ (possible n ks gs f δ) (uniform-prefixes f δ))))

  module _ (m : Nat) (ws : Keys m) where

    winners-by-prefixes : (f : Nat) (δ : Decisions) → winners m ws n δ ks gs ≡ size (possible n ks gs f δ) * (two^ (open-after n ks gs f δ) * per-row m ws n δ ks)
    winners-by-prefixes f δ = trans (cong (_* per-row m ws n δ ks) (direct-by-prefixes f δ)) (*-assoc (size (possible n ks gs f δ)) _ _)

    -- What CA25E counts at a stopped block are these prefixes.
    same-prefixes : (f : Nat) (δ : Decisions) (g : Bits n → A) → suc f ≤ need n δ ks → feasible-prefixes m ws (walk m ws f δ (block n ks gs g)) ≡ size (possible n ks gs f δ)
    same-prefixes f δ g short = trans (stopped (ends f δ (program n ks gs g)) (all-stopped n f δ ks gs g short)) (cong (λ εs → size (select φ εs)) (paid-ends n f δ ks gs g))
      where
      φ = feasible n ks gs
      w = per-row m ws n δ ks
      stopped : (es : List (End _)) → ((e : End _) → e ∈ es → snd e ≡ halted) → feasible-prefixes m ws (map (_, just w) (marked φ δ es)) ≡ size (select φ (map (λ e → follow δ (fst e)) es))
      stopped []             h = refl
      stopped ((r , k) ∷ es) h = trans (cong (λ k → stopped-yes m ws k (φ (follow δ r)) (just w) + feasible-prefixes m ws (map (_, just w) (marked φ δ es))) (h (r , k) (inl refl)))
        (one (φ (follow δ r)) (stopped es λ e m → h e (inr m)))
        where
        one : (b : Bool) {a : Nat} {εs : List Decisions} → a ≡ size εs → if-true b 1 + a ≡ size (keep-if b (follow δ r) εs)
        one true  e = cong suc e
        one false e = e

    -- So CA25E's lower number of a stopped block misses exactly the factor 2 to `open-after`.
    lower-is : (f : Nat) (δ : Decisions) (g : Bits n → A) → suc f ≤ need n δ ks → lower m ws δ (walk m ws f δ (block n ks gs g)) ≡ size (possible n ks gs f δ) * per-row m ws n δ ks
    lower-is f δ g short = trans (stopped-lower m ws f n δ ks gs g short) (cong (_* per-row m ws n δ ks) (same-prefixes f δ g short))

------------------------------------------------------------------------
-- 4. Selection. `fill` gives the assignments that a solution stands for, the same number for each
-- solution. The answer is the k-th of all assignments in the order of the block, for every k.

  selected-exact : (fill : Bits n → List B) (w : Nat) → ((ρ : Bits n) → size (fill ρ) ≡ w) → (f : Nat) (δ : Decisions) (k : Nat)
                 → nth (each (solved n δ ks gs) fill) k ≡ in-it (selected n ks gs w f δ k) λ ρ → nth (fill ρ)
  selected-exact fill w e f δ k = trans (cong (λ ρs → nth (each ρs fill) k) (sym (possible-rows f δ)))
    (trans (cong (λ xs → nth xs k) (each-each (λ ε → solved n ε ks gs) fill ps))
    (trans (skip-exact (λ ε → each (solved n ε ks gs) fill) _ ps (λ ε m → trans (size-each fill w (solved n ε ks gs) λ ρ _ → e ρ) (cong (_* w) (uniform-prefixes f δ ε m))) k)
    (inner (prefix-of _ ps k))))
    where
    ps = possible n ks gs f δ
    inner : (r : Maybe (Decisions × Nat)) → (in-it r λ ε → nth (each (solved n ε ks gs) fill)) ≡ in-it (in-it r λ ε → prefix-of w (solved n ε ks gs)) λ ρ → nth (fill ρ)
    inner nothing        = refl
    inner (just (ε , r)) = skip-exact fill w (solved n ε ks gs) (λ ρ _ → e ρ) r
