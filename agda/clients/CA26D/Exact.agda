{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26D, the theorems. The number is that of the different tuples which the solutions of the
-- block show, for all keys, decisions, guards and choices of positions. A paid search shows as
-- many, and one that stops shows none. The solutions and the caller's assignments are two other
-- numbers, with one factor more each.
module CA26D.Exact where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_)
open import Kics.Bag using (_≅_ ; to ; from ; sym ; trans ; cong ; subst)
open import Kics.Runtime
open import CA13H.Language using (Val ; _⇔_)
open import CA13H.Enumerate using (listed)
open import CA13H.Store using (Store ; In)
open import CA14C.Contract using (at-fuel ; ≤-or-more)
open import CA14C.Paths using (reflect)
open import CA14C.Program using (Keys ; Bits ; Guards ; Sat ; satisfies ; map ; program ; look)
import CA14C.Project as P
open import CA15A.Solve using (store ; by-store ; rows-exact ; Member ; store-means)
open import CA15A.Translate using (row ; aged ; row-aged ; aged-row ; look-aged)
open import CA15B.Count using (twice^)
open import CA15C.Finite using (size ; size-same ; val-discrete)
open import CA15D.Rows using (Row)
open import CA18D.Word using (consistent ; need)
open import CA19B.Plan using (block)
open import CA19B.Told using (told ; told-right ; satisfies-++ ; solved ; fixed-word)
open import CA19E.Count using (weight)
open import CA19E.Factor using (listed-weight)
open import CA20C.Partition using (Asks-only)
open import CA21J.Tuples using (picked)
open import CA23F.Interval using (per-row)
open import CA23F.Truth using (final ; by-blocks-final)
open import CA24K.Classes
open import CA24K.Image using (image ; image-size ; image-exact ; image-once ; as-row-read)
open import CA26D.Count
open import CA26D.Listed

private variable
  A B : Set

private
  pair : {j : Nat} {u v : Val j} {a b : Bool} → u ≡ v → a ≡ b → _≡_ {A = Val (suc j)} (u , a) (v , b)
  pair refl refl = refl

  in-map : (f : A → B) (xs : List A) {y : B} → y ∈ map f xs → Σ A λ x → (x ∈ xs) × (f x ≡ y)
  in-map f (x ∷ xs) (inl e) = x , inl refl , e
  in-map f (x ∷ xs) (inr m) = let z , i , e = in-map f xs m in z , inr i , e

  to-map : (f : A → B) (xs : List A) {x : A} → x ∈ xs → f x ∈ map f xs
  to-map f (x ∷ xs) (inl e) = inl (cong f e)
  to-map f (x ∷ xs) (inr m) = inr (to-map f xs m)

  none : (xs : List A) → ((a : A) → a ∈ xs → ⊥) → xs ≡ []
  none []       h = refl
  none (x ∷ xs) h = ⊥-elim (h x (inl refl))

  same-double : (c : Nat) → double^ c ≡ twice^ c
  same-double zero    = refl
  same-double (suc c) = trans (cong (double^ c +_) (end (double^ c))) (cong (λ k → k + k) (same-double c))
    where
    end : (a : Nat) → a + 0 ≡ a
    end zero    = refl
    end (suc a) = cong suc (end a)

-- A name of the store has the bit of its position.
picked-aged : (n j : Nat) (s : Chosen n j) (ρ : Bits n) → picked n j (aged-choice n j s) (aged n ρ) ≡ shown n j s ρ
picked-aged n zero    s       ρ = refl
picked-aged n (suc j) (s , x) ρ = pair (picked-aged n j s ρ) (look-aged n ρ x)

------------------------------------------------------------------------
-- 1. What a tuple is

module _ (n j : Nat) (s : Chosen n j) (δ : Decisions) (ks : Keys n) (gs : Guards n) where

  private
    G : Guards n
    G = told n δ ks ++ gs
    σ? = block-store n δ ks gs

  -- A row that agrees with the decisions, has one bit for each key, passes the guards, and shows v
  Solution : Val j → Set
  Solution v = Σ (Bits n) λ ρ → (consistent n δ ks ρ ≡ true) × ((satisfies n gs ρ ≡ true) × (shown n j s ρ ≡ v))

  private
    both-true : (a b : Bool) → (a && b) ≡ true → (a ≡ true) × (b ≡ true)
    both-true true b e = refl , e

    and-true : {a b : Bool} → a ≡ true → b ≡ true → (a && b) ≡ true
    and-true refl refl = refl

    G-is : (ρ : Bits n) → satisfies n G ρ ≡ (consistent n δ ks ρ && satisfies n gs ρ)
    G-is ρ = trans (satisfies-++ n (told n δ ks) gs ρ) (cong (_&& satisfies n gs ρ) (told-right n δ ks ρ))

  shown-exact : (v : Val j) → v ∈ all-shown n j s δ ks gs ⇔ Solution v
  shown-exact v = there , back
    where
    there : v ∈ all-shown n j s δ ks gs → Solution v
    there m = let ρ , i , e = in-map (shown n j s) (by-store n G) m
                  c , g = both-true _ _ (trans (sym (G-is ρ)) (from (reflect n G ρ) (to (rows-exact n G ρ) i)))
              in ρ , c , g , e
    back : Solution v → v ∈ all-shown n j s δ ks gs
    back (ρ , c , g , e) = subst (_∈ all-shown n j s δ ks gs) e
      (to-map (shown n j s) (by-store n G) (from (rows-exact n G ρ) (to (reflect n G ρ) (trans (G-is ρ) (and-true c g)))))

  tuple-exact : (v : Val j) → v ∈ different n j s δ ks gs ⇔ Solution v
  tuple-exact v = (λ m → fst (shown-exact v) (fst (same-members _ (all-shown n j s δ ks gs) v) m))
                , λ q → snd (same-members _ (all-shown n j s δ ks gs) v) (snd (shown-exact v) q)

------------------------------------------------------------------------
-- 2. The number

  private
    -- The same tuples by the names of the store
    by-name : (v : Val j) → v ∈ different n j s δ ks gs ⇔ Σ (Val n) λ ω → Member n σ? ω × (picked n j (aged-choice n j s) ω ≡ v)
    by-name v = there , back
      where
      there : v ∈ different n j s δ ks gs → Σ (Val n) λ ω → Member n σ? ω × (picked n j (aged-choice n j s) ω ≡ v)
      there m = let ρ , i , e = in-map (shown n j s) (by-store n G) (fst (same-members _ (all-shown n j s δ ks gs) v) m) in
        aged n ρ , snd (store-means n G (aged n ρ)) (subst (λ ρ → Sat n ρ G) (sym (row-aged n ρ)) (to (rows-exact n G ρ) i)) , trans (picked-aged n j s ρ) e
      back : (Σ (Val n) λ ω → Member n σ? ω × (picked n j (aged-choice n j s) ω ≡ v)) → v ∈ different n j s δ ks gs
      back (ω , i , e) = snd (same-members _ (all-shown n j s δ ks gs) v)
        (subst (_∈ all-shown n j s δ ks gs) (trans (trans (sym (picked-aged n j s (row n ω))) (cong (picked n j (aged-choice n j s)) (aged-row n ω))) e)
          (to-map (shown n j s) (by-store n G) (from (rows-exact n G (row n ω)) (fst (store-means n G ω) i))))

    counted-image : (r : Maybe (Store n)) (xs : List (Val j)) → ((a : Val j) (p q : a ∈ xs) → p ≡ q)
                  → ((v : Val j) → v ∈ xs ⇔ Σ (Val n) λ ω → Member n r ω × (picked n j (aged-choice n j s) ω ≡ v)) → size xs ≡ if-any (classes-in n j s r)
    counted-image nothing  xs o h = cong size (none xs λ v m → fst (snd (fst (h v) m)))
    counted-image (just σ) xs o h = trans (size-same xs (image n j σ R) o (image-once n j σ R)
        (λ v m → let ω , i , e = fst (h v) m in snd (image-exact n j σ R v) (ω , i , trans (as-row-read n j (aged-choice n j s) ω) e))
        (λ v m → let ω , i , e = fst (image-exact n j σ R v) m in snd (h v) (ω , i , trans (sym (as-row-read n j (aged-choice n j s) ω)) e)))
      (trans (image-size n j σ R) (sym (same-double (classes n j σ R))))
      where R = as-row n j (aged-choice n j s)

  -- As many as the exhaustive way keeps
  number-exact : size (different n j s δ ks gs) ≡ different-tuples n j s δ ks gs
  number-exact = counted-image σ? (different n j s δ ks gs) (is-once _ (all-shown n j s δ ks gs)) by-name

  -- Every list that has each tuple once is as long.
  any-list : (xs : List (Val j)) → ((a : Val j) (p q : a ∈ xs) → p ≡ q) → ((v : Val j) → v ∈ xs ⇔ Solution v) → size xs ≡ different-tuples n j s δ ks gs
  any-list xs o h = trans (size-same xs (different n j s δ ks gs) o (is-once _ (all-shown n j s δ ks gs))
    (λ v m → snd (tuple-exact v) (fst (h v) m)) (λ v m → snd (h v) (fst (tuple-exact v) m))) number-exact

------------------------------------------------------------------------
-- 3. The search. It pays for the open keys of the block, chosen or not. The number needs no unit.

  answered : Nat → List (Val j)
  answered f = once-each (val-discrete j) (answers (search f δ (program n ks gs (shown n j s))))

  private
    at : (f : Nat) → search f δ (program n ks gs (shown n j s)) ≡ at-fuel {n = need n δ ks} {f} (≤-or-more (need n δ ks) f) (all-shown n j s δ ks gs)
    at f = fixed-word n f δ ks gs (shown n j s)

    not-both : (a f : Nat) → a ≤ f → suc f ≤ a → ⊥
    not-both (suc a) (suc f) p q = not-both a f p q

  paid-search : (f : Nat) → need n δ ks ≤ f → (size (answered f) ≡ different-tuples n j s δ ks gs) × (status (search f δ (program n ks gs (shown n j s))) ≡ exhausted)
  paid-search f p with ≤-or-more (need n δ ks) f | at f
  ... | inl _ | e = trans (cong (λ o → size (once-each (val-discrete j) (answers o))) e) number-exact , cong status e
  ... | inr q | _ = ⊥-elim (not-both (need n δ ks) f p q)

  stopped-search : (f : Nat) → suc f ≤ need n δ ks → (answered f ≡ []) × (status (search f δ (program n ks gs (shown n j s))) ≡ cut)
  stopped-search f p with ≤-or-more (need n δ ks) f | at f
  ... | inl q | _ = ⊥-elim (not-both (need n δ ks) f q p)
  ... | inr _ | e = cong (λ o → once-each (val-discrete j) (answers o)) e , cong status e

------------------------------------------------------------------------
-- 4. The two other numbers

private
  one-later : (a b : Nat) → a + suc b ≡ suc (a + b)
  one-later zero    b = refl
  one-later (suc a) b = cong suc (one-later a b)

  twice : (a : Nat) → a * 2 ≡ a + a
  twice zero    = refl
  twice (suc a) = trans (cong (λ k → suc (suc k)) (twice a)) (cong suc (sym (one-later a a)))

  -- Each free name is on one of the two sides.
  sides : (w j : Nat) (σ : Store w) (r : Row w j) → weight w σ ≡ twice^ (classes w j σ r + hidden w j σ r)
  sides zero    j σ             r = refl
  sides (suc w) j (σ , just h)  r = sides w j σ (older w j h r)
  sides (suc w) j (σ , nothing) r = trans (twice (weight w σ)) (trans (cong (λ k → k + k) (sides w j σ o)) (by (mentions w j r)))
    where
    o = older w j (false , nothing) r
    by : (b : Bool) → twice^ (classes w j σ o + hidden w j σ o) + twice^ (classes w j σ o + hidden w j σ o)
                    ≡ twice^ (if-seen b (classes w j σ o) + unless-seen b (hidden w j σ o))
    by true  = refl
    by false = cong twice^ (sym (one-later (classes w j σ o) (hidden w j σ o)))

  size-map : (f : A → B) (xs : List A) → size (map f xs) ≡ size xs
  size-map f []       = refl
  size-map f (x ∷ xs) = cong suc (size-map f xs)

  one-size : (xs : List A) → P.size xs ≡ size xs
  one-size []       = refl
  one-size (x ∷ xs) = cong suc (one-size xs)

module _ (m : Nat) (ws : Keys m) (n j : Nat) (s : Chosen n j) (δ : Decisions) (ks : Keys n) (gs : Guards n) where

  private
    k = counted m ws n j s δ ks gs

  -- The first factor alone is the number of tuples, whatever the caller asks for.
  same-number : tuples k ≡ different-tuples n j s δ ks gs
  same-number with block-store n δ ks gs
  ... | nothing = refl
  ... | just σ  = refl

  solutions-exact : size (solved n δ ks gs) ≡ solutions k
  solutions-exact with block-store n δ ks gs
  ... | nothing = refl
  ... | just σ  = trans (size-map (row n) (listed n σ)) (trans (listed-weight n σ) (trans (sides n j σ R) (sym (same-double (classes n j σ R + hidden n j σ R)))))
    where R = as-row n j (aged-choice n j s)

  private
    times : assignments k ≡ solutions k * per-row m ws n δ ks
    times with block-store n δ ks gs
    ... | nothing = refl
    ... | just σ  = refl

  -- CA23F's final number: the assignments of the caller that win. The request names the open keys.
  assignments-exact : (g : Bits n → A) → Asks-only m ws δ (block n ks gs g) → final m ws δ (block n ks gs g) ≡ assignments k
  assignments-exact g a = trans (by-blocks-final m ws δ (block n ks gs g) a)
    (trans (cong (_* per-row m ws n δ ks) (trans (one-size (solved n δ ks gs)) solutions-exact)) (sym times))
