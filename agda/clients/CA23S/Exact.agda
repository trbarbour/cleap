{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23S, the theorems about the runtime. The list of tuples only gets longer with fuel,
-- and keeps its order. It lies in the attainable universe. When it is as long as the
-- universe, it is final, also at a cut. A tuple keeps the witness that it had.
module CA23S.Exact where

open import Kics.Base
open import Kics.Bag using (each ; to ; from ; ∈-each ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (answers ; _≤_)
open import CA13H.Language using (Var ; Val ; look ; Problem ; _⇔_)
open import CA13H.Brute using (sift ; passes-all) renaming (put to choose)
open import CA15B.Program using (Bits ; none ; Extends)
open import CA15B.Regions using (Path ; answer ; failure ; waiting ; paths)
open import CA15B.Link using (Keys ; Distinct ; agree-none)
open import CA15B.Count using (fill ; filled ; twice^)
open import CA15C.Finite using (Once ; size)
open import CA18C.Exact using (valuation ; bits ; valuation-bits ; passes-all-top ; top-part)
open import CA19C.Noted using (success ; successes ; later-of)
open import CA19C.Linked using (runtime-noted)
open import CA19C.Resumed using (path-by-path)
open import CA19D.Hide using (entry)
open import CA19D.Spec using (Search ; Leaf ; Tagged ; outer ; visible ; filtered ; expand ; expanded)
open import CA19D.Whole using (narrowed-rows ; entry-rows)
open import CA20E.Count using (Found ; runtime ; as-path)
open import CA20E.Readout using (rows-before ; readout-now ; readout-specified)
open import CA21J.Tuples
open import CA21J.Exact using (now ; exact ; distinct ; stays ; Seen ; left-found ; witness) renaming (listed to in-list)
open import CA23S.Lists
open import CA23S.Universe
open import CA23S.Order

private
  true-test : {A : Set} (P : A → Bool) (xs : List A) {y : A} → y ∈ sift P xs → P y ≡ true
  true-test P (x ∷ xs) {y} = by (P x) refl
    where
    by : (b : Bool) → P x ≡ b → y ∈ choose b x (sift P xs) → P y ≡ true
    by true  e (inl q) = subst (λ z → P z ≡ true) q e
    by true  e (inr m) = true-test P xs m
    by false e m       = true-test P xs m

  to-sift : {A : Set} (P : A → Bool) (xs : List A) {y : A} → y ∈ xs → P y ≡ true → y ∈ sift P xs
  to-sift P (x ∷ xs) {y} (inl refl) e = by (P x) e
    where
    by : (b : Bool) → b ≡ true → x ∈ choose b x (sift P xs)
    by true  _ = inl refl
    by false ()
  to-sift P (x ∷ xs) {y} (inr m) e = by (P x)
    where
    by : (b : Bool) → y ∈ choose b x (sift P xs)
    by true  = inr (to-sift P xs m e)
    by false = to-sift P xs m e

  right-end : {A : Set} (xs : List A) → xs ++ [] ≡ xs
  right-end []       = refl
  right-end (x ∷ xs) = cong (x ∷_) (right-end xs)

------------------------------------------------------------------------
-- 1. The question to the answers of a search, with conditions that stay behind

module _ (n k : Nat) (cs : Problem k) (es : Problem (k + n)) (zs : List (Found n k)) where

  asks : Problem (k + n) → Bool
  asks ds = any-left n k cs (ds ++ es) zs

  -- A yes has a completion, and the completion shows a tuple.
  asks-live : Live asks
  asks-live j s ds e = let x , m , q = left-found n k cs (ds ++ es) zs e in
    tuple-of n k j s x , subst (tuple-of n k j s x ∈_) (as-decided n k j s cs ds es zs) (in-list n k cs j s (ds ++ es) zs x m q)

------------------------------------------------------------------------
-- 2. The universe has the tuples of all bit rows that satisfy the caller's conditions, and
-- no others.

module _ (n k j : Nat) (s : Selection (k + n) j) (cs : Problem k) where

  private
    w = k + n
    all = universe n k j s cs

  Attainable : Val j → Set
  Attainable v = Σ (Val w) λ θ → (passes-all w (of-all n k cs) θ ≡ true) × (picked w j s θ ≡ v)

  private
    -- The free alternative has each row of bits as a completion.
    each-row : (θ : Val w) → Σ (Tagged w 0) λ x → (x ∈ each (free w ∷ []) (rows-before w 0 [])) × (outer (snd x) ≡ θ)
    each-row θ = (none w , (0 , θ)) , ∈-++ˡ (rows-before w 0 [] (free w)) (subst ((none w , (0 , θ)) ∈_) (sym as-listed) (to-sift _ (expand w 0 (as-path (free w))) there refl)) , refl
      where
      as-listed : rows-before w 0 [] (free w) ≡ filtered w 0 [] (expand w 0 (as-path (free w)))
      as-listed = trans (narrowed-rows w 0 [] (entry w 0 (as-path (free w)))) (cong (filtered w 0 []) (entry-rows w 0 (as-path (free w))))
      no-limit : (n : Nat) (ρ : Bits n) → Extends n (none n) ρ
      no-limit zero    ρ       = tt
      no-limit (suc n) (b , ρ) = tt , no-limit n ρ
      there : (none w , (0 , θ)) ∈ expand w 0 (as-path (free w))
      there = from (∈-each (fill w (none w)) (λ ρ → (none w , (0 , valuation w ρ)) ∷ [])) (bits w θ , from (filled w (none w) (bits w θ)) (no-limit w (bits w θ)) , inl (cong (λ θ → none w , (0 , θ)) (valuation-bits w θ)))

  universe-exact : (v : Val j) → v ∈ all ⇔ Attainable v
  universe-exact v = (λ m → let x , _ , q , e = witness w 0 [] j s (of-all n k cs) (free w ∷ []) v m in outer (snd x) , q , e)
                   , λ { (θ , q , refl) → let x , m , e = each-row θ in
                       subst (λ θ → picked w j s θ ∈ all) e (in-list w 0 [] j s (of-all n k cs) (free w ∷ []) x m (subst (λ θ → passes-all w (of-all n k cs) θ ≡ true) (sym e) q)) }

  -- It is part of the list of all bit strings, in the same order.
  in-strings : all ⊑ strings w j s []
  in-strings = subst (_⊑ strings w j s []) (sym (as-decided w 0 j s [] [] (of-all n k cs) (free w ∷ [])))
    (part-of (asks w 0 [] (of-all n k cs) (free w ∷ [])) (λ _ → true) (asks-live w 0 [] (of-all n k cs) (free w ∷ [])) j s [] λ v _ → string-in j s [] v)

  at-most-strings : size all ≤ twice^ j
  at-most-strings = subst (size all ≤_) (string-number j s []) (shorter in-strings)

  -- The loose bound: one string that can't occur makes 2^j too large.
  loose : (v : Val j) → (Attainable v → ⊥) → suc (size all) ≤ twice^ j
  loose v no = subst (suc (size all) ≤_) (string-number j s []) (strictly in-strings (string-in j s [] v) λ m → no (fst (universe-exact v) m))

  -- And only that does.
  tight : ((v : Val j) → Attainable v) → size all ≡ twice^ j
  tight h = both-ways (size all) (twice^ j) at-most-strings (subst (_≤ size all) (string-number j s []) (shorter back))
    where
    back : strings w j s [] ⊑ all
    back = subst (strings w j s [] ⊑_) (sym (as-decided w 0 j s [] [] (of-all n k cs) (free w ∷ [])))
      (part-of (λ _ → true) (asks w 0 [] (of-all n k cs) (free w ∷ [])) (λ j s ds _ → let v = zeros j in v , string-in j s ds v) j s []
        λ v _ → subst (v ∈_) (as-decided w 0 j s [] [] (of-all n k cs) (free w ∷ [])) (snd (universe-exact v) (h v)))
      where
      zeros : (j : Nat) → Val j
      zeros zero    = tt
      zeros (suc j) = zeros j , false

------------------------------------------------------------------------
-- 3. The runtime

module _ (n k j : Nat) (key : Keys n) (d : Distinct n key) (s : Selection (k + n) j) (cs : Problem k) (t : Search n k) where

  private
    tuples-at : Nat → List (Val j)
    tuples-at = now n k j key d s cs t
    all = universe n k j s cs

    question : Nat → Problem (k + n) → Bool
    question f = asks n k cs [] (answers (runtime n k key f t))

    same-list : (f : Nat) → tuples-at f ≡ decided (question f) j s []
    same-list f = as-decided n k j s cs [] [] (answers (runtime n k key f t))

  -- More fuel only puts tuples in between.
  grown : (f g : Nat) → tuples-at f ⊑ tuples-at (f + g)
  grown f g = subst (_⊑ tuples-at (f + g)) (sym (same-list f)) (subst (decided (question f) j s [] ⊑_) (sym (same-list (f + g)))
    (part-of (question f) (question (f + g)) (asks-live n k cs [] (answers (runtime n k key f t))) j s [] λ v m →
      subst (v ∈_) (same-list (f + g)) (stays n k j key d s cs t f g v (subst (v ∈_) (sym (same-list f)) m))))

  length-grows : (f g : Nat) → size (tuples-at f) ≤ size (tuples-at (f + g))
  length-grows f g = shorter (grown f g)

  -- The length is the number of different tuples: no list of them without repetition, in
  -- any order, is longer.
  most : (f : Nat) (vs : List (Val j)) → Once vs → ((v : Val j) → v ∈ vs → Seen n k j key d s cs t f v) → size vs ≤ size (tuples-at f)
  most f vs o h = no-longer vs (tuples-at f) o λ v m → snd (exact n k j key d s cs t f v) (h v m)

  -- So a list that somebody made earlier, in any order, is a lower bound for all later fuel.
  most-later : (f g : Nat) (vs : List (Val j)) → Once vs → ((v : Val j) → v ∈ vs → Seen n k j key d s cs t f v) → size vs ≤ size (tuples-at (f + g))
  most-later f g vs o h = ≤-step (size vs) (size (tuples-at f)) (size (tuples-at (f + g))) (most f vs o h) (length-grows f g)

  seen-attainable : (f : Nat) (v : Val j) → v ∈ tuples-at f → Attainable n k j s cs v
  seen-attainable f v m = let x , i , e = fst (exact n k j key d s cs t f v) m in
    outer (snd x) , trans (passes-all-top n k cs (outer (snd x))) (true-test _ (expanded n k f t) (subst (x ∈_) (readout-specified n k key d f cs t) i)) , e

  within : (f : Nat) → tuples-at f ⊑ all
  within f = subst (_⊑ all) (sym (same-list f)) (subst (decided (question f) j s [] ⊑_) (sym as-all)
    (part-of (question f) (asks (k + n) 0 [] (of-all n k cs) (free (k + n) ∷ [])) (asks-live n k cs [] (answers (runtime n k key f t))) j s [] λ v m →
      subst (v ∈_) as-all (snd (universe-exact n k j s cs v) (seen-attainable f v (subst (v ∈_) (sym (same-list f)) m)))))
    where
    as-all : all ≡ decided (asks (k + n) 0 [] (of-all n k cs) (free (k + n) ∷ [])) j s []
    as-all = as-decided (k + n) 0 j s [] [] (of-all n k cs) (free (k + n) ∷ [])

  at-most : (f : Nat) → size (tuples-at f) ≤ size all
  at-most f = shorter (within f)

  -- The main theorem. The status isn't asked: the run may be cut.
  saturated : (f : Nat) → size (tuples-at f) ≡ size all → tuples-at f ≡ all
  saturated f e = whole-list (within f) (subst (_≤ size (tuples-at f)) e (≤-self (size (tuples-at f))))
    where
    ≤-self : (n : Nat) → n ≤ n
    ≤-self zero    = tt
    ≤-self (suc n) = ≤-self n

  saturated-stays : (f : Nat) → size (tuples-at f) ≡ size all → (g : Nat) → tuples-at (f + g) ≡ tuples-at f
  saturated-stays f e g = sym (whole-list (grown f g) (subst (size (tuples-at (f + g)) ≤_) (sym e) (at-most (f + g))))

  -- Two fuels with equal lengths have equal lists, so a new tuple always shows in the length.
  same-length : (f g : Nat) → size (tuples-at (f + g)) ≤ size (tuples-at f) → tuples-at (f + g) ≡ tuples-at f
  same-length f g p = sym (whole-list (grown f g) p)

------------------------------------------------------------------------
-- 4. A tuple is named by itself. Its place can move, its witness doesn't.

  private
    noted-at : (f : Nat) → runtime n k key f t ≡ _
    noted-at f = runtime-noted n key d f [] (none n) (agree-none n key) t

    later : (f g : Nat) → answers (runtime n k key (f + g) t) ≡ each (paths n f (none n) t) (λ e → success e ++ later-of n g e)
    later f g = trans (cong answers (noted-at (f + g))) (path-by-path n f g (none n) t)

    answer-stays : (g : Nat) (ps : List (Path n (Leaf n k))) {z : Found n k} → z ∈ successes ps → z ∈ each ps (λ e → success e ++ later-of n g e)
    answer-stays g (e ∷ ps) {z} m = by (∈-++⁻ (success e) m)
      where
      by : (z ∈ success e) ⊎ (z ∈ successes ps) → z ∈ ((success e ++ later-of n g e) ++ each ps (λ e → success e ++ later-of n g e))
      by (inl i) = ∈-++ˡ (success e ++ later-of n g e) (∈-++ˡ (success e) i)
      by (inr i) = ∈-++ʳ (success e ++ later-of n g e) (answer-stays g ps i)

    completion-stays : (f g : Nat) (x : Tagged n k) → x ∈ readout-now n k key d f cs t → x ∈ readout-now n k key d (f + g) cs t
    completion-stays f g x h = let z , i , r = to (∈-each (answers (runtime n k key f t)) (rows-before n k cs)) h in
      from (∈-each (answers (runtime n k key (f + g) t)) (rows-before n k cs))
        (z , subst (z ∈_) (sym (later f g)) (answer-stays g (paths n f (none n) t) (subst (z ∈_) (cong answers (noted-at f)) i)) , r)

  record Entry (f : Nat) : Set where
    constructor entry-of
    field
      value  : Val j
      place  : value ∈ tuples-at f
      proof  : Tagged n k
      listed : proof ∈ readout-now n k key d f cs t
      shown  : tuple-of n k j s proof ≡ value
  open Entry public

  -- A first entry takes the witness that CA21J finds.
  first-entry : (f : Nat) (v : Val j) → v ∈ tuples-at f → Entry f
  first-entry f v m = let x , i , e = fst (exact n k j key d s cs t f v) m in entry-of v m x i e

  refine : (f g : Nat) → Entry f → Entry (f + g)
  refine f g (entry-of v m x i e) = entry-of v (moved (grown f g) m) x (completion-stays f g x i) e

  -- By definition the value and the witness are the old ones.
  kept : (f g : Nat) (a : Entry f) → (value (refine f g a) ≡ value a) × (proof (refine f g a) ≡ proof a)
  kept f g a = refl , refl

  number : {f : Nat} → Entry f → Nat
  number {f} a = place-of (tuples-at f) (place a)

  number-grows : (f g : Nat) (a : Entry f) → number a ≤ number (refine f g a)
  number-grows f g a = place-grows (grown f g) (place a)

  numbers-ordered : (f g : Nat) (a b : Entry f) → suc (number a) ≤ number b → suc (number (refine f g a)) ≤ number (refine f g b)
  numbers-ordered f g a b p = order-kept (grown f g) (place a) (place b) p
