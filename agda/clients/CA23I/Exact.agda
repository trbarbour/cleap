{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23I, the theorem. The specification lists all completions of the base alternative and
-- keeps those that satisfy every clause. Its length, for the runtime's own answers and under
-- the caller's conditions, is the count by cases. With one clause it is CA21I's count.
module CA23I.Exact where

open import Kics.Base
open import Kics.Bag using (each ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (answers ; status ; Exhausted)
open import CA13H.Language using (Val ; Problem)
open import CA13H.Brute using (sift ; passes-all) renaming (put to choose)
open import CA15B.Program using (Bits ; Partial ; none)
open import CA15B.Regions using (Path ; answer ; failure ; waiting ; paths)
open import CA15B.Link using (Keys ; Distinct ; agree-none ; states)
open import CA15B.Count using (fill ; twice^)
open import CA15C.Finite using (size)
open import CA15D.Rows using (map)
open import CA18C.Spec using (seen-under)
open import CA18C.Exact using (valuation ; beside)
open import CA18H.Lists using (total ; total-same ; size-each)
open import CA19C.Noted using (success ; successes ; later-of)
open import CA19C.Linked using (runtime-noted)
open import CA19C.Resumed using (path-by-path)
open import CA19D.Spec using (Branch ; locals ; completions ; Tagged ; visible ; filtered ; expand)
open import CA19D.Counts using (sift-each ; sift-map)
open import CA19D.Hide using (entry)
open import CA19D.Whole using (narrowed-rows ; entry-rows)
open import CA20E.Count using (Found ; as-path) renaming (completions to completions-of)
open import CA20E.Readout using (one-answer)
open import CA21I.Count using (Clause ; holds ; by-common ; by-own ; loose) renaming (count to count-one)
open import CA21I.Exact using (of-two ; sift-sift ; total-add)
open import CA23I.Cases

private variable
  A B : Set

------------------------------------------------------------------------
-- The specification: total rows and nothing else

completions* : {j : Nat} (l : Mixed j) → Val j → List (Val (locals (base l) + j))
completions* l v = sift (holds-all (clauses l)) (completions (base l) v)

expand* : (n k : Nat) → Path n (Leaf* n k) → List (Tagged n k)
expand* n k (σ , answer (s , l)) = each (fill n σ) λ ρ →
  map (λ θ → σ , (locals (base l) , θ)) (completions* l (beside n k (seen-under n k s ρ) (valuation n ρ)))
expand* n k (σ , failure)        = []
expand* n k (σ , waiting u)      = []

expanded* : (n k f : Nat) → Search* n k → List (Tagged n k)
expanded* n k f t = each (paths n f (none n) t) (expand* n k)

------------------------------------------------------------------------
-- Lists and sums

private
  add : {a b c d : Nat} → a ≡ b → c ≡ d → a + c ≡ b + d
  add refl refl = refl

  +-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  +-assoc zero    b c = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)

  +-zero : (a : Nat) → a + 0 ≡ a
  +-zero zero    = refl
  +-zero (suc a) = cong suc (+-zero a)

  &&-assoc : (a b c : Bool) → ((a && b) && c) ≡ (a && (b && c))
  &&-assoc true  b c = refl
  &&-assoc false b c = refl

  size-map : (g : A → B) (xs : List A) → size (map g xs) ≡ size xs
  size-map g []       = refl
  size-map g (_ ∷ xs) = cong suc (size-map g xs)

  size-++ : (xs ys : List A) → size (xs ++ ys) ≡ size xs + size ys
  size-++ []       ys = refl
  size-++ (_ ∷ xs) ys = cong suc (size-++ xs ys)

  total-++ : (g : A → Nat) (xs ys : List A) → total g (xs ++ ys) ≡ total g xs + total g ys
  total-++ g []       ys = refl
  total-++ g (x ∷ xs) ys = trans (cong (g x +_) (total-++ g xs ys)) (sym (+-assoc (g x) _ _))

  total-zero : (xs : List A) → total (λ _ → 0) xs ≡ 0
  total-zero []       = refl
  total-zero (x ∷ xs) = total-zero xs

  -- First over the rows or first over the cases
  either-first : (g : A → B → Nat) (xs : List A) (bs : List B) → total (λ x → total (g x) bs) xs ≡ total (λ b → total (λ x → g x b) xs) bs
  either-first g xs []       = total-zero xs
  either-first g xs (b ∷ bs) = trans (total-add (λ x → g x b) (λ x → total (g x) bs) xs) (cong (total (λ x → g x b) xs +_) (either-first g xs bs))

  sift-same : (P Q : A → Bool) → ((x : A) → P x ≡ Q x) → (xs : List A) → sift P xs ≡ sift Q xs
  sift-same P Q e []       = refl
  sift-same P Q e (x ∷ xs) = trans (cong (λ b → choose b x (sift P xs)) (e x)) (cong (choose (Q x) x) (sift-same P Q e xs))

  all-true : (xs : List A) → sift (λ _ → true) xs ≡ xs
  all-true []       = refl
  all-true (x ∷ xs) = cong (x ∷_) (all-true xs)

------------------------------------------------------------------------
-- 1. The cases share no row, and together they are the conjunction of the clauses. `P` is any
-- other test. Each clause is one use of CA21I's theorem, with the later clauses inside `P`.

module _ {j : Nat} (P : (m : Nat) → Val (m + j) → Bool) (v : Val j) where

  private
    passing : Branch j → Nat
    passing b = size (sift (P (locals b)) (completions b v))

  of-cases : (b : Branch j) (cs : List (Clause (locals b) j)) → size (sift (P (locals b)) (completions* (mixed b cs) v)) ≡ total passing (cases b cs)
  of-cases b []       = trans (cong (λ xs → size (sift (P (locals b)) xs)) (all-true (completions b v))) (sym (+-zero _))
  of-cases b (c ∷ cs) = trans (cong size inside) (trans (of-two b c Q v) (trans (add (side (by-common b c) cs) (side (by-own b c) cs)) (sym (total-++ passing (cases (by-common b c) cs) _))))
    where
    Q : Val (locals b + j) → Bool
    Q θ = holds-all cs θ && P (locals b) θ
    inside : sift (P (locals b)) (completions* (mixed b (c ∷ cs)) v) ≡ sift Q (sift (holds c) (completions b v))
    inside = trans (sift-sift _ _ (completions b v)) (trans (sift-same _ _ (λ θ → &&-assoc (holds c θ) (holds-all cs θ) (P (locals b) θ)) (completions b v)) (sym (sift-sift _ _ (completions b v))))
    side : (b′ : Branch j) (cs : List (Clause (locals b′) j)) → size (sift (λ θ → holds-all cs θ && P (locals b′) θ) (completions b′ v)) ≡ total passing (cases b′ cs)
    side b′ cs = trans (cong size (sym (sift-sift _ _ (completions b′ v)))) (of-cases b′ cs)

-- Two cases for each clause
case-number : {j : Nat} (b : Branch j) (cs : List (Clause (locals b) j)) → size (cases b cs) ≡ twice^ (size cs)
case-number b []       = refl
case-number b (c ∷ cs) = trans (size-++ (cases (by-common b c) cs) _) (add (case-number (by-common b c) cs) (case-number (by-own b c) cs))

------------------------------------------------------------------------
-- 2. One answer

module _ (n k : Nat) (cs : Problem k) where

  rows* : Found* n k → List (Tagged n k)
  rows* (σ , l) = filtered n k cs (expand* n k (σ , answer l))

  private
    tag : (σ : Partial n) (m : Nat) → Val (m + (k + n)) → Tagged n k
    tag σ m θ = σ , (m , θ)

    wanted : (σ : Partial n) (m : Nat) → Val (m + (k + n)) → Bool
    wanted σ m θ = passes-all k cs (visible n k (tag σ m θ))

    -- A readout is one sum over the rows of the path's region.
    spread : (σ : Partial n) (m : Nat) (g : Bits n → List (Val (m + (k + n))))
           → size (filtered n k cs (each (fill n σ) λ ρ → map (tag σ m) (g ρ))) ≡ total (λ ρ → size (sift (wanted σ m) (g ρ))) (fill n σ)
    spread σ m g = trans (cong size (sift-each _ _ (fill n σ))) (trans (size-each (fill n σ) _)
      (total-same _ _ (fill n σ) λ ρ _ → trans (cong size (sift-map _ _ (g ρ))) (size-map (tag σ m) _)))

    ordinary : (z : Found n k) → size (filtered n k cs (expand n k (as-path z))) ≡ completions-of n k cs z
    ordinary z = trans (sym (cong size (trans (narrowed-rows n k cs (entry n k (as-path z))) (cong (filtered n k cs) (entry-rows n k (as-path z)))))) (one-answer n k cs z)

  one-count : (z : Found* n k) → size (rows* z) ≡ count n k cs z
  one-count (σ , (s , mixed b ds)) = trans (spread σ (locals b) (λ ρ → completions* (mixed b ds) (at ρ))) (trans (total-same _ _ (fill n σ) λ ρ _ → of-cases (wanted σ) (at ρ) b ds)
    (trans (either-first (λ ρ b → size (sift (wanted σ (locals b)) (completions b (at ρ)))) (fill n σ) (cases b ds))
      (total-same _ _ (cases b ds) λ b _ → trans (sym (spread σ (locals b) (λ ρ → completions b (at ρ)))) (ordinary (σ , (s , b))))))
    where
    at : Bits n → Val (k + n)
    at ρ = beside n k (seen-under n k s ρ) (valuation n ρ)

------------------------------------------------------------------------
-- 3. The runtime's answers

module _ (n k : Nat) (key : Keys n) (d : Distinct n key) (f : Nat) (cs : Problem k) (t : Search* n k) where

  private
    noted-now : runtime* n k key f t ≡ _
    noted-now = runtime-noted n key d f [] (none n) (agree-none n key) t

    over-paths : (ps : List (Path n (Leaf* n k))) → size (filtered n k cs (each ps (expand* n k))) ≡ total (count n k cs) (successes ps)
    over-paths ps = trans (cong size (sift-each _ (expand* n k) ps)) (trans (size-each ps _) (go ps))
      where
      go : (ps : List (Path n (Leaf* n k))) → total (λ p → size (filtered n k cs (expand* n k p))) ps ≡ total (count n k cs) (successes ps)
      go []                     = refl
      go ((σ , answer l) ∷ ps)  = add (one-count n k cs (σ , l)) (go ps)
      go ((σ , failure) ∷ ps)   = go ps
      go ((σ , waiting u) ∷ ps) = go ps

  -- The main theorem: expand first, filter by all clauses and by the caller, and take the length
  exact : size (filtered n k cs (expanded* n k f t)) ≡ counted-now n k key f cs t
  exact = trans (over-paths (paths n f (none n) t)) (cong (λ o → total (count n k cs) (answers o)) (sym noted-now))

------------------------------------------------------------------------
-- 4. The number is about this fuel. If the runtime isn't cut, more fuel gives the same.

private
  ended-stays : {n : Nat} (g : Nat) (ps : List (Path n A)) → Exhausted (states ps) → each ps (λ e → success e ++ later-of n g e) ≡ successes ps
  ended-stays g []                     x = refl
  ended-stays g ((σ , answer a) ∷ ps)  x = cong ((σ , a) ∷_) (ended-stays g ps x)
  ended-stays g ((σ , failure) ∷ ps)   x = ended-stays g ps x
  ended-stays g ((σ , waiting _) ∷ ps) ()

final* : (n k : Nat) (key : Keys n) (d : Distinct n key) (cs : Problem k) (t : Search* n k) (f : Nat)
       → Exhausted (status (runtime* n k key f t)) → (g : Nat) → counted-now n k key (f + g) cs t ≡ counted-now n k key f cs t
final* n k key d cs t f x g = cong (total (count n k cs)) (trans (cong answers (noted-at (f + g))) (trans (path-by-path n f g (none n) t)
  (trans (ended-stays g (paths n f (none n) t) (subst (λ o → Exhausted (status o)) (noted-at f) x)) (sym (cong answers (noted-at f))))))
  where
  noted-at : (f : Nat) → runtime* n k key f t ≡ _
  noted-at f = runtime-noted n key d f [] (none n) (agree-none n key) t

------------------------------------------------------------------------
-- 5. The earlier counts are the cases of one clause and of none.

module _ (n k : Nat) (cs : Problem k) (σ : Partial n) (s : _) (b : Branch (k + n)) where

  one-clause : (c : Clause (locals b) (k + n)) → count n k cs (σ , (s , mixed b (c ∷ []))) ≡ count-one n k cs (σ , (s , loose b (just c)))
  one-clause c = refl

  no-clause : count n k cs (σ , (s , mixed b [])) ≡ completions-of n k cs (σ , (s , b))
  no-clause = +-zero _
