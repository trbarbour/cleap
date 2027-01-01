{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37C: the rows of the chain that answers leave, with x, y and z, and what a search has of them.
-- Here a request is about rows: "without those where the draw is v". A branch may then lose all its rows.
module CA37C.Rows where

open import Agda.Builtin.Nat using (_==_)
open import Kics.Base
open import Kics.Bag
open import Kics.Runtime hiding (exact; run)
open import CA10F.Closed using (single)
open import CA11H.Closed using (only-if)
open import CA11H.Direct using (when)
open import CA31A.Stock using (Answer)
open import CA33B.Draws using (Draw; fixed; ask)
open import CA35B.Depths using (not)
open import CA35B.Rows using (nums; sift; Of; of; walked; each≡; each-++; each-sift; when-each; sift-++; ⊑-self)
open import CA35C.Asked
open import CA35C.Chain using (tree-at)
open import CA36C.Presets using (Says; Expresses; values; drop-values)

Row : Set
Row = Nat × Nat × Nat

of-draw : Which → Row → Nat
of-draw first  (x , _ , _) = x
of-draw second (_ , y , _) = y
of-draw third  (_ , _ , z) = z

-- The numbers that the answers leave of a draw up to m
numbers : Answers → Which → Nat → List Nat
numbers l w m = nums (left-by l w m)

rows : Answers → Nat → List Row
rows l b = each (numbers l first b) λ x → each (numbers l second x) λ y → each (numbers l third y) λ z → (x , y , z) ∷ []

isn't : Which → Nat → Row → Bool
isn't w v r = not (of-draw w r == v)

-- What is wanted: the rows where the draw isn't v, in their order
without : Answers → Nat → Which → Nat → List Row
without l b w v = sift (isn't w v) (rows l b)

-- New answers that say it
Does : Answers → Nat → Which → Nat → Answers → Set
Does l b w v q = rows (q ++ l) b ≡ without l b w v

------------------------------------------------------------------------
-- 1. What a search has of the rows

-- A user sees x and y, where x + y + z is the target. So z is known, and no row comes twice.
seen : Nat → List Row → List (Nat × Nat)
seen t rs = each rs λ { (x , y , z) → when (t == ((x + y) + z)) ((x , y) ∷ []) }

private
  each-each : {A B C : Set} (xs : List A) (f : A → List B) (g : B → List C) → each (each xs f) g ≡ each xs λ x → each (f x) g
  each-each []       f g = refl
  each-each (x ∷ xs) f g = trans (each-++ (f x) g) (cong (each (f x) g ++_) (each-each xs f g))

  ++-none : {A : Set} (xs : List A) → (xs ++ []) ≡ xs
  ++-none []       = refl
  ++-none (x ∷ xs) = cong (x ∷_) (++-none xs)

  paid : {A : Set} (t k : Nat) (o : Outcome A) (xs : List A) → Of xs o → Of (when (t == k) xs) (only-if t k o)
  paid zero    zero    o xs h = h
  paid zero    (suc k) o xs h = of tt λ _ → refl
  paid (suc t) zero    o xs h = of tt λ _ → refl
  paid (suc t) (suc k) o xs h = paid t k o xs h

-- All of them in order if it ended, some of them in order if it was cut, at every supply and fuel
searched-rows : (l : Answers) (b t fuel : Nat) (s : Supply) → Of (seen t (rows l b)) (search fuel (names s b t l) (tree-at s b t))
searched-rows l b t fuel s = subst (Of (seen t (rows l b))) (sym (derived l b t fuel s)) (subst (λ xs → Of xs (expected l b t fuel)) flat
  (walked fuel (left-by l first b) _ _ λ x f → walked f (left-by l second x) _ _ λ y g → walked g (left-by l third y) _ _ λ z _ → paid t ((x + y) + z) (single (x , y)) ((x , y) ∷ []) (of (⊑-self ((x , y) ∷ [])) λ _ → refl)))
  where
  flat : (each (numbers l first b) λ x → each (numbers l second x) λ y → each (numbers l third y) λ z → when (t == ((x + y) + z)) ((x , y) ∷ [])) ≡ seen t (rows l b)
  flat = sym (trans (each-each (numbers l first b) _ _) (each≡ (numbers l first b) λ x → trans (each-each (numbers l second x) _ _) (each≡ (numbers l second x) λ y →
    trans (each-each (numbers l third y) _ _) (each≡ (numbers l third y) λ z → ++-none _))))

------------------------------------------------------------------------
-- 2. CA36C's successes are successes here.

private
  each-offered : {B : Set} {P : Nat → Set} (d : Draw) (f g : Nat → List B) → Offers P d → ((u : Nat) → P u → f u ≡ g u) → each (nums d) f ≡ each (nums d) g
  each-offered (fixed u) f g p       h = cong (_++ []) (h u p)
  each-offered (ask u d) f g (p , r) h = join≡ (h u p) (each-offered d f g r h)
    where
    join≡ : {A : Set} {xs xs′ ys ys′ : List A} → xs ≡ xs′ → ys ≡ ys′ → (xs ++ ys) ≡ (xs′ ++ ys′)
    join≡ refl refl = refl

  sift-each : {A B : Set} (p : B → Bool) (xs : List A) (f : A → List B) → sift p (each xs f) ≡ each xs λ x → sift p (f x)
  sift-each p []       f = refl
  sift-each p (x ∷ xs) f = trans (sift-++ p (f x) (each xs f)) (cong (sift p (f x) ++_) (sift-each p xs f))

-- The wanted rows, with the test at the single row
spread : (l : Answers) (b : Nat) (w : Which) (v : Nat)
       → without l b w v ≡ (each (numbers l first b) λ x → each (numbers l second x) λ y → each (numbers l third y) λ z → when (isn't w v (x , y , z)) ((x , y , z) ∷ []))
spread l b w v = trans (sift-each p (numbers l first b) _) (each≡ (numbers l first b) λ x → trans (sift-each p (numbers l second x) _) (each≡ (numbers l second x) λ y →
  trans (sift-each p (numbers l third y) _) (each≡ (numbers l third y) λ z → ++-none _)))
  where p = isn't w v

module _ (l : Answers) (v k : Nat) (a : Answer) where

  private
    fewer : (w : Which) (m : Nat) → Says l w v ((w , k) , a) m → numbers (((w , k) , a) ∷ l) w m ≡ sift (λ u → not (u == v)) (numbers l w m)
    fewer w m e = trans (sym (cong values e)) (drop-values v (left-by l w m))

    -- A draw without v, with anything behind it
    tested : {B : Set} (w : Which) (m : Nat) → Says l w v ((w , k) , a) m → (f : Nat → List B)
           → each (numbers (((w , k) , a) ∷ l) w m) f ≡ each (numbers l w m) λ u → when (not (u == v)) (f u)
    tested w m e f = trans (cong (λ xs → each xs f) (fewer w m e)) (each-sift (λ u → not (u == v)) (numbers l w m) f)

  one-before : (b : Nat) (w : Which) → Expresses l w v b (k , a) → Does l b w v (((w , k) , a) ∷ [])
  one-before b first h = trans (trans (tested first b h _) (each≡ (numbers l first b) λ x →
    trans (when-each (not (x == v)) (numbers l second x) _) (each≡ (numbers l second x) λ y → when-each (not (x == v)) (numbers l third y) _))) (sym (spread l b first v))
  one-before b second h = trans (each-offered (left-by l first b) _ _ h λ x e → trans (tested second x e _) (each≡ (numbers l second x) λ y → when-each (not (y == v)) (numbers l third y) _)) (sym (spread l b second v))
  one-before b third h = trans (each-offered (left-by l first b) _ _ h λ x h′ → each-offered (left-by l second x) _ _ h′ λ y e → tested third y e _) (sym (spread l b third v))
