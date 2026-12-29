{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33B: what is left of a draw `upTo m` when decisions were made before the search. No
-- premise says that its questions are open. Some may be answered, in any order, twice, or
-- where the search never comes.
module CA33B.Draws where

open import Agda.Builtin.Nat using (_-_)
open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Types using (Natᴸ; choiceᴺ)
open import Kics.Supplies using (Below; own; below-left; below-right; own-right)
open import Kics.Examples using (upToᴸ)
open import Link.States using (decided-here; decided-other)
open import Search.Programs using (numᴸ)
open import CA10F.Closed using (walk; next; Asks; Reaches; Open; Keeps)
open import CA32A.Loops using (_fits_; verdict)

------------------------------------------------------------------------
-- 1. The rest of a draw: open questions, each with the number that it offers, and then the one
-- number that comes without a question.

data Draw : Set where
  fixed : Nat → Draw
  ask   : Nat → Draw → Draw

-- `decided` is the runtime's own lookup. So the first of two decisions about a key counts.
-- After a yes nobody asks about smaller numbers, whatever was decided about them.
rest  : Decisions → Supply → Nat → Draw
restC : Maybe Bool → Decisions → Supply → Nat → Draw
rest δ s zero    = fixed zero
rest δ s (suc m) = restC (decided s δ) δ s m
restC (just false) δ s m = fixed (suc m)
restC (just true)  δ s m = rest δ (next s) m
restC nothing      δ s m = ask (suc m) (rest δ (next s) m)

-- The numbers that are still possible, in the search's order, each with the questions that
-- are open on its path
paths : Draw → List (Nat × Nat)
paths (fixed v) = (v , 0) ∷ []
paths (ask v d) = (v , 1) ∷ each (paths d) λ { (w , q) → one (w , suc q) }

-- The most questions on a path. It's the last number's.
most : Draw → Nat
most (fixed v) = 0
most (ask v d) = suc (most d)

most-is-most : (d : Draw) (v q : Nat) → (v , q) ∈ paths d → q ≤ most d
most-is-most (fixed w) v q (inl e) = subst (λ p → snd p ≤ 0) e tt
most-is-most (ask w d) v q (inl e) = subst (λ p → snd p ≤ suc (most d)) e tt
most-is-most (ask w d) v q (inr m) with to (∈-each (paths d) _) m
... | (u , p) , i , inl e = subst (λ p → snd p ≤ suc (most d)) e (most-is-most d u p i)

most-is-there : (d : Draw) → Σ Nat λ v → (v , most d) ∈ paths d
most-is-there (fixed v) = v , inl refl
most-is-there (ask v d) = let u , i = most-is-there d in u , inr (from (∈-each (paths d) _) ((u , most d) , i , inl refl))

------------------------------------------------------------------------
-- 2. The search of what is left, by the draw alone

walk-rest : {A : Set} → Nat → Draw → (Nat → Nat → Outcome A) → Outcome A
walk-rest f       (fixed v) K = K v f
walk-rest zero    (ask v d) K = outcome [] cut
walk-rest (suc f) (ask v d) K = join (K v f) (walk-rest f d K)

private
  below-next : (s : Supply) {i : ID} → Below (next s) i → Below s i
  below-next s b = below-right s (below-left (right s) b)

  not-next : (s : Supply) → Below (next s) s → ⊥
  not-next s b = own-right s (below-left (right s) b)

  keeps-one : (s : Supply) (c : Bool) (δ : Decisions) → Keeps s δ ((s , c) ∷ δ)
  keeps-one s c δ i n = decided-other i s c δ λ { refl → n (own s) }

  join≡ : {A : Set} {o o′ u u′ : Outcome A} → o ≡ o′ → u ≡ u′ → join o u ≡ join o′ u′
  join≡ refl refl = refl

-- What is left depends on the decisions below the draw's place, and on no others.
rest-kept : (m : Nat) (s : Supply) (δ δ′ : Decisions) → ((i : ID) → Below s i → decided i δ′ ≡ decided i δ) → rest δ′ s m ≡ rest δ s m
rest-kept zero    s δ δ′ k = refl
rest-kept (suc m) s δ δ′ k = trans (cong (λ d → restC d δ′ s m) (k s (own s))) (go (decided s δ))
  where
  below : rest δ′ (next s) m ≡ rest δ (next s) m
  below = rest-kept m (next s) δ δ′ λ i b → k i (below-next s b)
  go : (d : Maybe Bool) → restC d δ′ s m ≡ restC d δ s m
  go (just false) = refl
  go (just true)  = below
  go nothing      = cong (ask (suc m)) below

module _ {A : Set} (T : Natᴸ → Tree A) (asks : Asks T) where

  -- CA10F's `drawn` asks for open questions. Here δ is any list of decisions.
  drawn-after : (K : Nat → Nat → Outcome A) (m : Nat) (s : Supply) (f : Nat) (δ : Decisions)
              → ((v g : Nat) (ε : Decisions) → Reaches s m v ε → Keeps s δ ε → search g ε (T (numᴸ v)) ≡ K v g)
              → search f δ (T (upToᴸ s (numᴸ m))) ≡ walk-rest f (rest δ s m) K
  drawn-after K zero    s f δ h = h zero f δ refl λ _ _ → refl
  drawn-after K (suc m) s f δ h = trans (cong (search f δ) (asks s _ _)) (split (decided s δ) refl f)
    where
    l r : Tree A
    l = T (numᴸ (suc m))
    r = T (upToᴸ (next s) (numᴸ m))

    split : (d : Maybe Bool) → decided s δ ≡ d → (f : Nat) → searchC d f δ s l r ≡ walk-rest f (restC d δ s m) K
    split (just false) e f       = h (suc m) f δ (inl (e , refl)) λ _ _ → refl
    split (just true)  e f       = drawn-after K m (next s) f δ λ v g ε reach k →
      h v g ε (inr (trans (k s (not-next s)) e , reach)) λ i n → k i λ b → n (below-next s b)
    split nothing      e zero    = refl
    split nothing      e (suc f) = join≡
      (h (suc m) f _ (inl (decided-here s false δ , refl)) (keeps-one s false δ))
      (trans (drawn-after K m (next s) f ((s , true) ∷ δ) λ v g ε reach k →
          h v g ε (inr (trans (k s (not-next s)) (decided-here s true δ) , reach)) λ i n → trans (k i λ b → n (below-next s b)) (keeps-one s true δ i n))
        (cong (λ d → walk-rest f d K) (rest-kept m (next s) δ ((s , true) ∷ δ) λ i b → decided-other i s true δ λ { refl → not-next s b })))

------------------------------------------------------------------------
-- 3. The walk as a loop over the paths, with a limit for questions

private
  _⧺[] : {A : Set} (xs : List A) → (xs ++ []) ≡ xs
  [] ⧺[]       = refl
  (x ∷ xs) ⧺[] = cong (x ∷_) (xs ⧺[])

  each-none : {A B : Set} (xs : List A) → each xs (λ _ → []) ≡ ([] {A = B})
  each-none []       = refl
  each-none (x ∷ xs) = each-none xs

  -- Over the paths behind one more question
  behind : {B : Set} (ps : List (Nat × Nat)) (f : Nat × Nat → List B)
         → each (each ps λ { (w , q) → one (w , suc q) }) f ≡ each ps λ { (w , q) → f (w , suc q) }
  behind []       f = refl
  behind (p ∷ ps) f = cong (f (fst p , suc (snd p)) ++_) (behind ps f)

  answers-join : {A : Set} (o u : Outcome A) → answers (join o u) ≡ (answers o ++ answers u)
  answers-join (outcome xs p) (outcome ys q) = refl

  status-join : {A : Set} (o u : Outcome A) → status (join o u) ≡ both (status o) (status u)
  status-join (outcome xs p) (outcome ys q) = refl

  -- A longer path fits only where a shorter one does.
  weaker : (m n f : Nat) → both (verdict (n fits f)) (verdict ((m + n) fits f)) ≡ verdict ((m + n) fits f)
  weaker m zero    f       = refl
  weaker m (suc n) zero    = none m
    where
    none : (m : Nat) → cut ≡ verdict ((m + suc n) fits zero)
    none zero    = refl
    none (suc m) = refl
  weaker m (suc n) (suc f) = trans (cong (λ q → both (verdict (n fits f)) (verdict (q fits suc f))) (+-suc m n))
    (trans (weaker m n f) (cong (λ q → verdict (q fits suc f)) (sym (+-suc m n))))
    where
    +-suc : (m n : Nat) → m + suc n ≡ suc (m + n)
    +-suc zero    n = refl
    +-suc (suc m) n = cong suc (+-suc m n)

open import CA11H.Direct using (when)

walk-answers : {A : Set} (d : Draw) (f : Nat) (K : Nat → Nat → Outcome A)
             → answers (walk-rest f d K) ≡ each (paths d) λ { (v , q) → when (q fits f) (answers (K v (f - q))) }
walk-answers (fixed v) f       K = sym (answers (K v f) ⧺[])
walk-answers (ask v d) zero    K = sym (trans (behind (paths d) _) (each-none (paths d)))
walk-answers (ask v d) (suc f) K = trans (answers-join (K v f) (walk-rest f d K))
  (cong (answers (K v f) ++_) (trans (walk-answers d f K) (sym (behind (paths d) _))))

walk-status : {A : Set} (d : Draw) (n f : Nat) (K : Nat → Nat → Outcome A) → ((v g : Nat) → status (K v g) ≡ verdict (n fits g))
            → status (walk-rest f d K) ≡ verdict ((most d + n) fits f)
walk-status (fixed v) n f       K h = h v f
walk-status (ask v d) n zero    K h = refl
walk-status (ask v d) n (suc f) K h = trans (status-join (K v f) (walk-rest f d K))
  (trans (both≡ (h v f) (walk-status d n f K h)) (weaker (most d) n f))
  where
  both≡ : {p q r s : Status} → p ≡ q → r ≡ s → both p r ≡ both q s
  both≡ refl refl = refl

------------------------------------------------------------------------
-- 4. With all questions open the rest is the whole draw, and the walk is CA10F's.

whole : Nat → Draw
whole zero    = fixed zero
whole (suc m) = ask (suc m) (whole m)

rest-open : (m : Nat) (s : Supply) (δ : Decisions) → Open s δ → rest δ s m ≡ whole m
rest-open zero    s δ o = refl
rest-open (suc m) s δ o = trans (cong (λ d → restC d δ s m) (o s (own s))) (cong (ask (suc m)) (rest-open m (next s) δ λ i b → o i (below-next s b)))

walk-whole : {A : Set} (m f : Nat) (K : Nat → Nat → Outcome A) → walk-rest f (whole m) K ≡ walk f m K
walk-whole zero    f       K = refl
walk-whole (suc m) zero    K = refl
walk-whole (suc m) (suc f) K = cong (join (K (suc m) f)) (walk-whole m f K)

most-whole : (m : Nat) → most (whole m) ≡ m
most-whole zero    = refl
most-whole (suc m) = cong suc (most-whole m)
