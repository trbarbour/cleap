{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21I, the theorem. The specification lists all completions of the base alternative and
-- keeps those that satisfy the clause. Its length, for the runtime's own answers and under the
-- caller's conditions, is the count by cases.
module CA21I.Exact where

open import Kics.Base
open import Kics.Bag using (each ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (answers ; status ; Exhausted)
open import CA13H.Language using (Val ; look ; _is_ ; Problem)
open import CA13H.Brute using (sift ; passes ; passes-all ; flip ; same) renaming (put to choose)
open import CA15B.Program using (Bits ; Partial ; none)
open import CA15B.Regions using (Path ; answer ; failure ; waiting ; paths)
open import CA15B.Link using (Keys ; Distinct ; agree-none ; states)
open import CA15B.Count using (fill)
open import CA15C.Finite using (size)
open import CA15D.Rows using (map ; above)
open import CA18C.Spec using (seen-under)
open import CA18C.Exact using (valuation ; beside)
open import CA18H.Lists using (total ; total-same ; size-each)
open import CA19C.Noted using (Success ; success ; successes ; later-of)
open import CA19C.Linked using (runtime-noted)
open import CA19C.Resumed using (path-by-path)
open import CA19D.Spec using (Branch ; branch ; locals ; says ; skip ; completions ; Tagged ; visible ; filtered ; expand)
open import CA19D.Counts using (sift-each ; sift-map)
open import CA19D.Hide using (entry)
open import CA19D.Whole using (narrowed-rows ; entry-rows)
open import CA20E.Count using (Found ; as-path ; all-completions) renaming (completions to completions-of)
open import CA20E.Readout using (one-answer ; rows-before)
open import CA21I.Count

private variable
  A B : Set

------------------------------------------------------------------------
-- The specification: total rows and nothing else

allowed : {j : Nat} (l : Loose j) → Val (locals (base l) + j) → Bool
allowed (loose b nothing)  θ = true
allowed (loose b (just c)) θ = holds c θ

completions⁺ : {j : Nat} (l : Loose j) → Val j → List (Val (locals (base l) + j))
completions⁺ l v = sift (allowed l) (completions (base l) v)

expand⁺ : (n k : Nat) → Path n (Leaf⁺ n k) → List (Tagged n k)
expand⁺ n k (σ , answer (s , l)) = each (fill n σ) λ ρ →
  map (λ θ → σ , (locals (base l) , θ)) (completions⁺ l (beside n k (seen-under n k s ρ) (valuation n ρ)))
expand⁺ n k (σ , failure)        = []
expand⁺ n k (σ , waiting u)      = []

expanded⁺ : (n k f : Nat) → Search⁺ n k → List (Tagged n k)
expanded⁺ n k f t = each (paths n f (none n) t) (expand⁺ n k)

------------------------------------------------------------------------
-- Counting what passes a test

private
  one : Bool → Nat
  one true  = 1
  one false = 0

  size-put : (b : Bool) (x : A) (xs : List A) → size (choose b x xs) ≡ one b + size xs
  size-put true  x xs = refl
  size-put false x xs = refl

  add : {a b c d : Nat} → a ≡ b → c ≡ d → a + c ≡ b + d
  add refl refl = refl

  +-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  +-assoc zero    b c = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)

  +-swap : (a b c : Nat) → a + (b + c) ≡ b + (a + c)
  +-swap zero    b c = refl
  +-swap (suc a) b c = trans (cong suc (+-swap a b c)) (sym (shift b a c))
    where
    shift : (b a c : Nat) → b + suc (a + c) ≡ suc (b + (a + c))
    shift zero    a c = refl
    shift (suc b) a c = cong suc (shift b a c)

  +-zero : (a : Nat) → a + 0 ≡ a
  +-zero zero    = refl
  +-zero (suc a) = cong suc (+-zero a)

  -- (a + b) + (c + d), with the middle ones exchanged
  middle : (a b c d : Nat) → (a + b) + (c + d) ≡ (a + c) + (b + d)
  middle a b c d = trans (+-assoc a b (c + d)) (trans (cong (a +_) (+-swap b c d)) (sym (+-assoc a c (b + d))))

  size-map : (g : A → B) (xs : List A) → size (map g xs) ≡ size xs
  size-map g []       = refl
  size-map g (_ ∷ xs) = cong suc (size-map g xs)

-- If each row passes `Q` as often as it passes `Q₁` and `Q₂` together, the numbers add up.
splits : (Q Q₁ Q₂ : A → Bool) → ((x : A) → one (Q x) ≡ one (Q₁ x) + one (Q₂ x)) → (xs : List A)
       → size (sift Q xs) ≡ size (sift Q₁ xs) + size (sift Q₂ xs)
splits Q Q₁ Q₂ e []       = refl
splits Q Q₁ Q₂ e (x ∷ xs) = trans (size-put (Q x) x _) (trans (add (e x) (splits Q Q₁ Q₂ e xs))
  (trans (middle (one (Q₁ x)) (one (Q₂ x)) _ _) (sym (add (size-put (Q₁ x) x _) (size-put (Q₂ x) x _)))))

sift-sift : (P Q : A → Bool) (xs : List A) → sift P (sift Q xs) ≡ sift (λ x → Q x && P x) xs
sift-sift P Q []       = refl
sift-sift P Q (x ∷ xs) = by (Q x)
  where
  by : (b : Bool) → sift P (choose b x (sift Q xs)) ≡ choose (b && P x) x (sift (λ x → Q x && P x) xs)
  by true  = cong (choose (P x) x) (sift-sift P Q xs)
  by false = sift-sift P Q xs

total-add : (g h : A → Nat) (xs : List A) → total (λ x → g x + h x) xs ≡ total g xs + total h xs
total-add g h []       = refl
total-add g h (x ∷ xs) = trans (cong (g x + h x +_) (total-add g h xs)) (middle (g x) (h x) _ _)

------------------------------------------------------------------------
-- The cases share no row, and together they are the clause.

private
  same-flip : (a b : Bool) → same a (flip b) ≡ flip (same a b)
  same-flip true  b     = refl
  same-flip false true  = refl
  same-flip false false = refl

  -- c: the common literal; o: the private one; a: the conditions; p: the caller
  two-cases : (c o a p : Bool) → one ((a && (c || o)) && p) ≡ one ((c && a) && p) + one ((flip c && (o && a)) && p)
  two-cases true  o     true  true  = refl
  two-cases true  o     true  false = refl
  two-cases true  o     false p     = refl
  two-cases false true  true  true  = refl
  two-cases false true  true  false = refl
  two-cases false true  false p     = refl
  two-cases false false true  p     = refl
  two-cases false false false p     = refl

  third-case : (c o a p : Bool) → one (a && p) ≡ one ((a && (c || o)) && p) + one ((flip c && (flip o && a)) && p)
  third-case true  o     true  true  = refl
  third-case true  o     true  false = refl
  third-case true  o     false p     = refl
  third-case false true  true  true  = refl
  third-case false true  true  false = refl
  third-case false true  false p     = refl
  third-case false false true  true  = refl
  third-case false false true  false = refl
  third-case false false false p     = refl

module _ {j : Nat} (b : Branch j) (c : Clause (locals b) j) (P : Val (locals b + j) → Bool) (v : Val j) where

  private
    m  = locals b
    a? = passes-all (m + j) (says b)
    c? = passes (m + j) (common-is c (if-common c))
    o? = passes (m + j) (own-is c (if-own c))
    not-c : (θ : Val (m + j)) → passes (m + j) (common-is c (flip (if-common c))) θ ≡ flip (c? θ)
    not-c θ = same-flip (look (m + j) θ (skip m (common c))) (if-common c)
    not-o : (θ : Val (m + j)) → passes (m + j) (own-is c (flip (if-own c))) θ ≡ flip (o? θ)
    not-o θ = same-flip (look (m + j) θ (near m (own c))) (if-own c)
    clause? : Val (m + j) → Bool
    clause? θ = (a? θ && (c? θ || o? θ)) && P θ
    kept : size (sift P (completions⁺ (loose b (just c)) v)) ≡ size (sift clause? (above m v))
    kept = cong size (trans (cong (sift P) (sift-sift (holds c) a? (above m v))) (sift-sift P _ (above m v)))

  of-two : size (sift P (completions⁺ (loose b (just c)) v)) ≡ size (sift P (completions (by-common b c) v)) + size (sift P (completions (by-own b c) v))
  of-two = trans kept (trans (splits clause? (λ θ → (c? θ && a? θ) && P θ) (λ θ → (passes (m + j) (common-is c (flip (if-common c))) θ && (o? θ && a? θ)) && P θ)
      (λ θ → trans (two-cases (c? θ) (o? θ) (a? θ) (P θ)) (cong (λ d → one ((c? θ && a? θ) && P θ) + one ((d && (o? θ && a? θ)) && P θ)) (sym (not-c θ)))) (above m v))
    (sym (add (cong size (sift-sift P _ (above m v))) (cong size (sift-sift P _ (above m v))))))

  and-missed : size (sift P (completions b v)) ≡ size (sift P (completions⁺ (loose b (just c)) v)) + size (sift P (completions (by-neither b c) v))
  and-missed = trans (cong size (sift-sift P a? (above m v)))
    (trans (splits (λ θ → a? θ && P θ) clause? (λ θ → (passes (m + j) (common-is c (flip (if-common c))) θ && (passes (m + j) (own-is c (flip (if-own c))) θ && a? θ)) && P θ)
      (λ θ → trans (third-case (c? θ) (o? θ) (a? θ) (P θ))
        (trans (cong (λ d → one (clause? θ) + one ((d && (flip (o? θ) && a? θ)) && P θ)) (sym (not-c θ)))
               (cong (λ d → one (clause? θ) + one ((passes (m + j) (common-is c (flip (if-common c))) θ && (d && a? θ)) && P θ)) (sym (not-o θ))))) (above m v))
    (sym (add kept (cong size (sift-sift P _ (above m v))))))

------------------------------------------------------------------------
-- One answer

module _ (n k : Nat) (cs : Problem k) where

  rows⁺ : Found⁺ n k → List (Tagged n k)
  rows⁺ (σ , l) = filtered n k cs (expand⁺ n k (σ , answer l))

  private
    tag : (σ : Partial n) (m : Nat) → Val (m + (k + n)) → Tagged n k
    tag σ m θ = σ , (m , θ)

    -- A readout is one sum over the rows of the path's region.
    spread : (σ : Partial n) (m : Nat) (g : Bits n → List (Val (m + (k + n))))
           → size (filtered n k cs (each (fill n σ) λ ρ → map (tag σ m) (g ρ))) ≡ total (λ ρ → size (sift (λ θ → passes-all k cs (visible n k (tag σ m θ))) (g ρ))) (fill n σ)
    spread σ m g = trans (cong size (sift-each _ _ (fill n σ))) (trans (size-each (fill n σ) _)
      (total-same _ _ (fill n σ) λ ρ _ → trans (cong size (sift-map _ _ (g ρ))) (size-map (tag σ m) _)))

    ordinary : (z : Found n k) → size (filtered n k cs (expand n k (as-path z))) ≡ completions-of n k cs z
    ordinary z = trans (sym (cong size (trans (narrowed-rows n k cs (entry n k (as-path z))) (cong (filtered n k cs) (entry-rows n k (as-path z)))))) (one-answer n k cs z)

    all-true : (xs : List A) → sift (λ _ → true) xs ≡ xs
    all-true []       = refl
    all-true (x ∷ xs) = cong (x ∷_) (all-true xs)

    each-same : (g h : A → List B) → ((x : A) → g x ≡ h x) → (xs : List A) → each xs g ≡ each xs h
    each-same g h e []       = refl
    each-same g h e (x ∷ xs) = two (e x) (each-same g h e xs)
      where
      two : {a a′ b b′ : List _} → a ≡ a′ → b ≡ b′ → a ++ b ≡ a′ ++ b′
      two refl refl = refl

    no-clause : (σ : Partial n) (s : _) (b : Branch (k + n)) → rows⁺ (σ , (s , loose b nothing)) ≡ filtered n k cs (expand n k (σ , answer (s , b)))
    no-clause σ s b = cong (filtered n k cs) (each-same _ _ (λ ρ → cong (map (tag σ (locals b))) (all-true _)) (fill n σ))

  one-count : (z : Found⁺ n k) → size (rows⁺ z) ≡ count n k cs z
  one-count (σ , (s , loose b nothing))  = trans (cong size (no-clause σ s b)) (trans (ordinary (σ , (s , b))) (sym (+-zero _)))
  one-count (σ , (s , loose b (just c))) = trans (spread σ m _) (trans (total-same _ _ (fill n σ) λ ρ _ → of-two b c _ _) (trans (total-add _ _ (fill n σ))
    (add (trans (sym (spread σ m _)) (ordinary (σ , (s , by-common b c)))) (trans (trans (sym (spread σ m _)) (ordinary (σ , (s , by-own b c)))) (sym (+-zero _))))))
    where m = locals b

  -- Without the clause: what is counted and what the clause takes away
  one-missed : (z : Found⁺ n k) → completions-of n k cs (without-clause z) ≡ count n k cs z + count-missed n k cs z
  one-missed (σ , (s , loose b nothing))  = sym (trans (+-zero _) (+-zero _))
  one-missed (σ , (s , loose b (just c))) = trans (sym (ordinary (σ , (s , b)))) (trans (spread σ m _) (trans (total-same _ _ (fill n σ) λ ρ _ → and-missed b c _ _) (trans (total-add _ _ (fill n σ))
    (add (trans (sym (spread σ m _)) (one-count (σ , (s , loose b (just c))))) (trans (trans (sym (spread σ m _)) (ordinary (σ , (s , by-neither b c)))) (sym (+-zero _)))))))
    where m = locals b

------------------------------------------------------------------------
-- The runtime's answers

module _ (n k : Nat) (key : Keys n) (d : Distinct n key) (f : Nat) (cs : Problem k) (t : Search⁺ n k) where

  private
    zs = answers (runtime⁺ n k key f t)
    noted-now : runtime⁺ n k key f t ≡ _
    noted-now = runtime-noted n key d f [] (none n) (agree-none n key) t

    over-paths : (ps : List (Path n (Leaf⁺ n k))) → size (filtered n k cs (each ps (expand⁺ n k))) ≡ total (count n k cs) (successes ps)
    over-paths ps = trans (cong size (sift-each _ (expand⁺ n k) ps)) (trans (size-each ps _) (go ps))
      where
      go : (ps : List (Path n (Leaf⁺ n k))) → total (λ p → size (filtered n k cs (expand⁺ n k p))) ps ≡ total (count n k cs) (successes ps)
      go []                     = refl
      go ((σ , answer l) ∷ ps)  = add (one-count n k cs (σ , l)) (go ps)
      go ((σ , failure) ∷ ps)   = go ps
      go ((σ , waiting u) ∷ ps) = go ps

  -- The main theorem: expand first, filter by the clause and by the caller, and take the length
  exact : size (filtered n k cs (expanded⁺ n k f t)) ≡ counted-now n k key f cs t
  exact = trans (over-paths (paths n f (none n) t)) (cong (λ o → total (count n k cs) (answers o)) (sym noted-now))

  -- CA20E's number for the same answers without their clauses
  before-clauses : Nat
  before-clauses = all-completions n k cs (map without-clause zs)

  all-missed : Nat
  all-missed = total (count-missed n k cs) zs

  before : before-clauses ≡ counted-now n k key f cs t + all-missed
  before = trans (go zs) (total-add _ _ zs)
    where
    go : (zs : List (Found⁺ n k)) → total (completions-of n k cs) (map without-clause zs) ≡ total (λ z → count n k cs z + count-missed n k cs z) zs
    go []       = refl
    go (z ∷ zs) = add (one-missed n k cs z) (go zs)

  -- The old number exactly if the clauses take nothing away
  vacuous : all-missed ≡ 0 → counted-now n k key f cs t ≡ before-clauses
  vacuous e = sym (trans before (trans (cong (counted-now n k key f cs t +_) e) (+-zero _)))

  only-vacuous : counted-now n k key f cs t ≡ before-clauses → all-missed ≡ 0
  only-vacuous e = cancel (counted-now n k key f cs t) (trans (sym before) (sym e))
    where
    pred : Nat → Nat
    pred zero    = zero
    pred (suc a) = a
    cancel : (a : Nat) {b : Nat} → a + b ≡ a → b ≡ 0
    cancel zero    e = e
    cancel (suc a) e = cancel a (cong pred e)

------------------------------------------------------------------------
-- The number is about this fuel. If the runtime isn't cut, more fuel gives the same answers.

private
  ended-stays : {n : Nat} (g : Nat) (ps : List (Path n A)) → Exhausted (states ps) → each ps (λ e → success e ++ later-of n g e) ≡ successes ps
  ended-stays g []                     x = refl
  ended-stays g ((σ , answer a) ∷ ps)  x = cong ((σ , a) ∷_) (ended-stays g ps x)
  ended-stays g ((σ , failure) ∷ ps)   x = ended-stays g ps x
  ended-stays g ((σ , waiting _) ∷ ps) ()

final⁺ : (n k : Nat) (key : Keys n) (d : Distinct n key) (cs : Problem k) (t : Search⁺ n k) (f : Nat)
       → Exhausted (status (runtime⁺ n k key f t)) → (g : Nat) → counted-now n k key (f + g) cs t ≡ counted-now n k key f cs t
final⁺ n k key d cs t f x g = cong (total (count n k cs)) (trans (cong answers (noted-at (f + g))) (trans (path-by-path n f g (none n) t)
  (trans (ended-stays g (paths n f (none n) t) (subst (λ o → Exhausted (status o)) (noted-at f) x)) (sym (cong answers (noted-at f))))))
  where
  noted-at : (f : Nat) → runtime⁺ n k key f t ≡ _
  noted-at f = runtime-noted n key d f [] (none n) (agree-none n key) t
