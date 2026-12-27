{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22I, the theorems. The final number of successful rows is defined without fuel. It
-- lies in both intervals at every cut, more fuel never widens an interval, and the marks
-- change neither the ends nor the status.
module CA22I.Exact where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_)
open import Kics.Bag using (to ; from ; from-to ; each ; yes ; no ; unique ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice ; sameID ; decided ; search ; status ; Exhausted ; _≤_ ; ≤-refl)
open import CA14C.Program using (Keys ; Bits ; Guards ; satisfies ; program ; map ; select ; keep-if ; rows ; models)
open import CA14C.Paths using (select-in ; rows-in ; map-in)
open import CA14C.Project using (size)
open import CA15C.Finite using (size-same) renaming (Once to No-repeats ; size to size′)
open import CA18D.Word using (need ; Alias ; Aliases ; Preset ; Presets ; Same ; Consistent ; consistent ; sameID-sound)
open import CA18D.Paths using (consistent≅)
open import CA19B.Told using (solved ; solved-models)
open import CA19B.Plan using (Plan ; Route ; block ; split ; tree)
open import CA19B.Table using (follow ; completions ; unguarded ; how-many ; power)
open import CA20C.Ends
open import CA20C.Assign
open import CA20C.Partition using (Covers ; CoversC ; Completes ; own ; place)
open import CA20C.Order using (assignments ; by-path ; permutation ; assignments-once ; by-path-once ; total ; counted)
open import CA22I.Bounds

private variable
  A B : Set

------------------------------------------------------------------------
-- Numbers and lists

private
  plus : {a a′ b b′ : Nat} → a ≡ a′ → b ≡ b′ → a + b ≡ a′ + b′
  plus refl refl = refl

  +-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  +-assoc zero    b c = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)

  ≤-trans : (a b c : Nat) → a ≤ b → b ≤ c → a ≤ c
  ≤-trans zero    b       c       p q = tt
  ≤-trans (suc a) (suc b) (suc c) p q = ≤-trans a b c p q

  ≤-more : (a b c : Nat) → a ≤ b → a ≤ c + b
  ≤-more a b zero    p = p
  ≤-more a b (suc c) p = up a (c + b) (≤-more a b c p)
    where
    up : (a b : Nat) → a ≤ b → a ≤ suc b
    up zero    b       p = tt
    up (suc a) (suc b) p = up a b p

  ≤-plus : (a a′ b b′ : Nat) → a ≤ a′ → b ≤ b′ → a + b ≤ a′ + b′
  ≤-plus zero    a′       b b′ p q = ≤-more b b′ a′ q
  ≤-plus (suc a) (suc a′) b b′ p q = ≤-plus a a′ b b′ p q

  ≤-same : {a b : Nat} → a ≡ b → a ≤ b
  ≤-same {a} e = subst (a ≤_) e (≤-refl a)

  -- `≤` along two equations
  ≤-as : {a a′ b b′ : Nat} → a ≡ a′ → b ≡ b′ → a′ ≤ b′ → a ≤ b
  ≤-as refl refl p = p

  ≤-at : (a : Nat) {b b′ : Nat} → b ≡ b′ → a ≤ b′ → a ≤ b
  ≤-at a refl p = p

  if-≤ : (b : Bool) (n : Nat) → if-true b n ≤ n
  if-≤ true  n = ≤-refl n
  if-≤ false n = tt

  size-++ : (xs ys : List A) → size (xs ++ ys) ≡ size xs + size ys
  size-++ []       ys = refl
  size-++ (_ ∷ xs) ys = cong suc (size-++ xs ys)

  sizes : (xs : List A) → size xs ≡ size′ xs
  sizes []       = refl
  sizes (x ∷ xs) = cong suc (sizes xs)

  select-++ : (p : A → Bool) (xs ys : List A) → select p (xs ++ ys) ≡ select p xs ++ select p ys
  select-++ p []       ys = refl
  select-++ p (x ∷ xs) ys with p x
  ... | true  = cong (x ∷_) (select-++ p xs ys)
  ... | false = select-++ p xs ys

  select-once : (p : A → Bool) (xs : List A) → No-repeats xs → No-repeats (select p xs)
  select-once p xs o y q r = trans (sym (from-to s q)) (trans (cong (from s) (both (o y _ _) (bit-once _ _))) (from-to s r))
    where
    s = select-in p xs y
    both : {P Q : Set} {a a′ : P} {b b′ : Q} → a ≡ a′ → b ≡ b′ → (a , b) ≡ (a′ , b′)
    both refl refl = refl
    bit-once : {b : Bool} (e e′ : b ≡ true) → e ≡ e′
    bit-once {b} = unique (λ { false false → yes refl ; false true → no (λ ()) ; true false → no (λ ()) ; true true → yes refl })

  -- How many of the list pass the test
  passing : (A → Bool) → List A → Nat
  passing p xs = size (select p xs)

  passing-≤ : (p : A → Bool) (xs : List A) → passing p xs ≤ size xs
  passing-≤ p []       = tt
  passing-≤ p (x ∷ xs) with p x
  ... | true  = passing-≤ p xs
  ... | false = ≤-more (passing p xs) (size xs) 1 (passing-≤ p xs)

  passing-all : (p : A → Bool) (xs : List A) → ((x : A) → x ∈ xs → p x ≡ true) → passing p xs ≡ size xs
  passing-all p []       h = refl
  passing-all p (x ∷ xs) h = trans (cong (λ b → size (keep-if b x (select p xs))) (h x (inl refl))) (cong suc (passing-all p xs λ y m → h y (inr m)))

  passing-none : (p : A → Bool) (xs : List A) → ((x : A) → x ∈ xs → p x ≡ false) → passing p xs ≡ 0
  passing-none p []       h = refl
  passing-none p (x ∷ xs) h = trans (cong (λ b → size (keep-if b x (select p xs))) (h x (inl refl))) (passing-none p xs λ y m → h y (inr m))

  true≢false : true ≡ false → ⊥
  true≢false ()

two^-power : (k : Nat) → two^ k ≡ power k
two^-power zero    = refl
two^-power (suc k) = trans (double (two^ k)) (plus (two^-power k) (two^-power k))
  where
  +-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
  +-suc zero    b = refl
  +-suc (suc a) b = cong suc (+-suc a b)
  double : (n : Nat) → n * 2 ≡ n + n
  double zero    = refl
  double (suc n) = cong suc (trans (cong suc (double n)) (sym (+-suc n n)))

------------------------------------------------------------------------
-- 1. The final number: no fuel and no search. `runs` follows one assignment to its result.

succeeds : Maybe A → Bool
succeeds (just _) = true
succeeds nothing  = false

wins : (m : Nat) → Keys m → Decisions → Tree A → Bits m → Bool
wins m ws δ t ρ = succeeds (runs (assigned m ws δ ρ) t)

final : (m : Nat) → Keys m → Decisions → Tree A → Nat
final m ws δ t = size (select (wins m ws δ t) (assignments m ws δ))

------------------------------------------------------------------------
-- 2. Its share at each end

module _ (m : Nat) (ws : Keys m) (δ : Decisions) (t : Tree A) (h : Covers m ws δ t) (f : Nat) where

  private
    W : Bits m → Bool
    W = wins m ws δ t

    rows-of : End A → List (Bits m)
    rows-of e = completions m ws δ (fst e)

    completing : (e : End A) (ρ : Bits m) → ρ ∈ rows-of e → Completes m ws δ (fst e) ρ
    completing e ρ i = to (consistent≅ m (follow δ (fst e)) ws ρ) (snd (to (select-in _ (rows m) ρ) (subst (ρ ∈_) (unguarded m (follow δ (fst e)) ws) i)))

    size-rows : (e : End A) → size (rows-of e) ≡ weight m ws δ e
    size-rows e = trans (how-many m ws δ (fst e)) (sym (two^-power (need m (follow δ (fst e)) ws)))

    -- The end is the row's own fate, and its bits agree with what was decided.
    fate-of : (e : End A) → e ∈ ends f δ t → (ρ : Bits m) → Completes m ws δ (fst e) ρ → e ≡ fate (assigned m ws δ ρ) f δ t
    fate-of e q ρ c = own m ws ρ δ f δ t h e q c

    respects : (e : End A) → e ∈ ends f δ t → (ρ : Bits m) → Completes m ws δ (fst e) ρ → Respects (assigned m ws δ ρ) δ
    respects e q ρ c = assigned-respects m ws δ ρ (from (place m ws ρ f δ t h) (e , q , c))

    share : End A → Nat
    share e = passing W (rows-of e)

    shares : List (End A) → Nat
    shares []       = 0
    shares (e ∷ es) = share e + shares es

    in-ends : (es : List (End A)) → passing W (by-path m ws δ es) ≡ shares es
    in-ends []       = refl
    in-ends (e ∷ es) = trans (cong size (select-++ W (rows-of e) _)) (trans (size-++ (select W (rows-of e)) _) (cong (share e +_) (in-ends es)))

    final-shares : final m ws δ t ≡ shares (ends f δ t)
    final-shares = trans (trans (sizes _) (trans (size-same _ _ (select-once W _ (assignments-once m ws δ t h f)) (select-once W _ (by-path-once m ws δ t h f)) there back) (sym (sizes _)))) (in-ends (ends f δ t))
      where
      there : (ρ : Bits m) → ρ ∈ select W (assignments m ws δ) → ρ ∈ select W (by-path m ws δ (ends f δ t))
      there ρ i = let j , k = to (select-in W _ ρ) i in from (select-in W _ ρ) (from (permutation m ws δ t h f ρ) j , k)
      back : (ρ : Bits m) → ρ ∈ select W (by-path m ws δ (ends f δ t)) → ρ ∈ select W (assignments m ws δ)
      back ρ i = let j , k = to (select-in W _ ρ) i in from (select-in W _ ρ) (to (permutation m ws δ t h f ρ) j , k)

    result-of : (e : End A) → e ∈ ends f δ t → (ρ : Bits m) → Completes m ws δ (fst e) ρ → Goes-on (snd e) → runs (assigned m ws δ ρ) t ≡ outcome-of (snd e)
    result-of e q ρ c g = trans (fate-result (assigned m ws δ ρ) f δ t (respects e q ρ c) (subst (λ x → Goes-on (snd x)) (fate-of e q ρ c) g)) (cong (λ x → outcome-of (snd x)) (sym (fate-of e q ρ c)))

    share-won : (r : Route) (v : A) → (r , won v) ∈ ends f δ t → share (r , won v) ≡ weight m ws δ (r , won v)
    share-won r v q = trans (passing-all W _ λ ρ i → cong succeeds (result-of _ q ρ (completing (r , won v) ρ i) tt)) (size-rows (r , won v))

    share-lost : (r : Route) → (r , lost) ∈ ends f δ t → share (r , lost) ≡ 0
    share-lost r q = passing-none W _ λ ρ i → cong succeeds (result-of _ q ρ (completing (r , lost) ρ i) tt)

    share-≤ : (e : End A) → share e ≤ weight m ws δ e
    share-≤ e = ≤-at (share e) (sym (size-rows e)) (passing-≤ W (rows-of e))

  -- A mark is honest if `false` is only at ends all of whose rows fail.
  Honest : List (Marked A) → Set
  Honest es = (x : Marked A) → x ∈ es → fst x ≡ false → (ρ : Bits m) → Completes m ws δ (fst (snd x)) ρ → runs (assigned m ws δ ρ) t ≡ nothing

  private
    from-below : (es : List (Marked A)) → ((x : Marked A) → x ∈ es → snd x ∈ ends f δ t) → least m ws δ es ≤ shares (map snd es)
    from-below []             i = tt
    from-below ((b , e) ∷ es) i = ≤-plus (sure (snd e) (weight m ws δ e)) (share e) _ _ (here e (i (b , e) (inl refl))) (from-below es λ x q → i x (inr q))
      where
      here : (e : End A) → e ∈ ends f δ t → sure (snd e) (weight m ws δ e) ≤ share e
      here (r , won v)  q = ≤-same (sym (share-won r v q))
      here (r , lost)   q = tt
      here (r , halted) q = tt

    from-above : (es : List (Marked A)) → ((x : Marked A) → x ∈ es → snd x ∈ ends f δ t) → Honest es → shares (map snd es) ≤ most m ws δ es
    from-above []             i o = tt
    from-above ((b , e) ∷ es) i o = ≤-plus (share e) (possible b (snd e) (weight m ws δ e)) _ _ (here b e (i (b , e) (inl refl)) (o (b , e) (inl refl))) (from-above es (λ x q → i x (inr q)) (λ x q → o x (inr q)))
      where
      here : (b : Bool) (e : End A) → e ∈ ends f δ t → (b ≡ false → (ρ : Bits m) → Completes m ws δ (fst e) ρ → runs (assigned m ws δ ρ) t ≡ nothing)
           → share e ≤ possible b (snd e) (weight m ws δ e)
      here b     (r , won v)  q o = ≤-same (share-won r v q)
      here b     (r , lost)   q o = ≤-same (share-lost r q)
      here true  (r , halted) q o = share-≤ (r , halted)
      here false (r , halted) q o = ≤-same (passing-none W _ λ ρ i → cong succeeds (o refl ρ (completing (r , halted) ρ i)))

    marked-ends : (es : List (Marked A)) → map snd es ≡ ends f δ t → (x : Marked A) → x ∈ es → snd x ∈ ends f δ t
    marked-ends es e x q = subst (snd x ∈_) e (inside es x q)
      where
      inside : (es : List (Marked A)) (x : Marked A) → x ∈ es → snd x ∈ map snd es
      inside (y ∷ es) x (inl refl) = inl refl
      inside (y ∷ es) x (inr q)    = inr (inside es x q)

  -- Any honest marks of the search's own ends give two bounds.
  between : (es : List (Marked A)) → map snd es ≡ ends f δ t → Honest es → (least m ws δ es ≤ final m ws δ t) × (final m ws δ t ≤ most m ws δ es)
  between es e o = ≤-at (least m ws δ es) final-here (from-below es (marked-ends es e)) , ≤-as {b = most m ws δ es} final-here refl (from-above es (marked-ends es e) o)
    where
    final-here : final m ws δ t ≡ shares (map snd es)
    final-here = trans final-shares (cong shares (sym e))

  -- A successful end has a row, and that row succeeds.
  won-row : (r : Route) (v : A) → (r , won v) ∈ ends f δ t
          → Σ (Bits m) λ ρ → ((r , won v) ≡ fate (assigned m ws δ ρ) f δ t) × (Respects (assigned m ws δ ρ) δ × (runs (assigned m ws δ ρ) t ≡ just v))
  won-row r v q = by (rows-of e) (size-rows e) λ ρ i → completing e ρ i
    where
    e = (r , won v)
    positive : (k : Nat) → two^ k ≡ 0 → ⊥
    positive zero    ()
    positive (suc k) p = positive k (half (two^ k) p)
      where
      half : (n : Nat) → n * 2 ≡ 0 → n ≡ 0
      half zero p = refl
    by : (ρs : List (Bits m)) → size ρs ≡ weight m ws δ e → ((ρ : Bits m) → ρ ∈ ρs → Completes m ws δ r ρ)
       → Σ (Bits m) λ ρ → (e ≡ fate (assigned m ws δ ρ) f δ t) × (Respects (assigned m ws δ ρ) δ × (runs (assigned m ws δ ρ) t ≡ just v))
    by []       s c = ⊥-elim (positive (need m (follow δ r) ws) (sym s))
    by (ρ ∷ ρs) s c = ρ , fate-of e q ρ (c ρ (inl refl)) , respects e q ρ (c ρ (inl refl)) , result-of e q ρ (c ρ (inl refl)) tt

private
  unmark : (es : List (End A)) → map snd (plain es) ≡ es
  unmark []       = refl
  unmark (e ∷ es) = cong (e ∷_) (unmark es)

  all-true : (es : List (End A)) (x : Marked A) → x ∈ plain es → fst x ≡ true
  all-true (e ∷ es) x (inl refl) = refl
  all-true (e ∷ es) x (inr q)    = all-true es x q

-- The basic interval, for any covered tree at any fuel
in-interval : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) → Covers m ws δ t
            → (fst (interval m ws f δ t) ≤ final m ws δ t) × (final m ws δ t ≤ snd (interval m ws f δ t))
in-interval m ws f δ t h = between m ws δ t h f (plain (ends f δ t)) (unmark (ends f δ t))
  λ x q e → ⊥-elim (true≢false (trans (sym (all-true (ends f δ t) x q)) e))

------------------------------------------------------------------------
-- 3. The marks of a plan are honest.

private
  some-in : (xs : List A) (x : A) → x ∈ xs → some xs ≡ true
  some-in (y ∷ xs) x q = refl

  a-member : (xs : List A) → some xs ≡ true → Σ A λ x → x ∈ xs
  a-member (x ∷ xs) e = x , inl refl

  -- The rows that the solver gives
  in-solved : (n : Nat) (δ : Decisions) (ks : Keys n) (gs : Guards n) (ρ : Bits n) → Consistent n δ ks ρ → satisfies n gs ρ ≡ true → ρ ∈ solved n δ ks gs
  in-solved n δ ks gs ρ c s = subst (ρ ∈_) (sym (solved-models n δ ks gs)) (from (select-in (consistent n δ ks) (models n gs) ρ) (from (select-in (satisfies n gs) (rows n) ρ) (from (rows-in n ρ) tt , s) , from (consistent≅ n δ ks ρ) c))

  of-solved : (n : Nat) (δ : Decisions) (ks : Keys n) (gs : Guards n) (ρ : Bits n) → ρ ∈ solved n δ ks gs → Consistent n δ ks ρ × (satisfies n gs ρ ≡ true)
  of-solved n δ ks gs ρ q = to (consistent≅ n δ ks ρ) (snd a) , snd (to (select-in (satisfies n gs) (rows n) ρ) (fst a))
    where a = to (select-in (consistent n δ ks) (models n gs) ρ) (subst (ρ ∈_) (solved-models n δ ks gs) q)

  -- An assignment draws rows that agree with it.
  draws-consistent : (n : Nat) (δ : Decisions) (α : ID → Bool) (ks : Keys n) → Respects α δ → Consistent n δ ks (draws n α ks)
  draws-consistent n δ α ks h = bits n ks , same n ks
    where
    bits : (n : Nat) (ks : Keys n) → Presets n δ ks (draws n α ks)
    bits zero    _        = tt
    bits (suc n) (i , is) = here (decided i δ) (h i) , bits n is
      where
      here : (c : Maybe Bool) → ((b : Bool) → c ≡ just b → α i ≡ b) → Preset c (α i)
      here nothing  k = tt
      here (just b) k = sym (k b refl)
    others : (n : Nat) (i : ID) (ks : Keys n) → Alias n i (α i) ks (draws n α ks)
    others zero    i _        = tt
    others (suc n) i (j , js) = here (sameID j i) refl , others n i js
      where
      here : (b : Bool) → sameID j i ≡ b → Same b (α i) (α j)
      here true  e = cong α (sym (sameID-sound j i e))
      here false e = tt
    same : (n : Nat) (ks : Keys n) → Aliases n ks (draws n α ks)
    same zero    _        = tt
    same (suc n) (i , is) = others n i is , same n is

  feasible-if : (n : Nat) (ks : Keys n) (gs : Guards n) (α : ID → Bool) (δ : Decisions) → Respects α δ → satisfies n gs (draws n α ks) ≡ true → feasible n ks gs δ ≡ true
  feasible-if n ks gs α δ h s = some-in (solved n δ ks gs) (draws n α ks) (in-solved n δ ks gs _ (draws-consistent n δ α ks h) s)

  -- An assignment agrees with all that its own path decided.
  respects-fate : (α : ID → Bool) (f : Nat) (δ : Decisions) (t : Tree A) → Respects α δ → Respects α (follow δ (fst (fate α f δ t)))
  respects-fate α f δ (ret _)        h = h
  respects-fate α f δ fail           h = h
  respects-fate α f δ (choice i l r) h = go (decided i δ) f
    where
    by : (b : Bool) → α i ≡ b → (f : Nat) → Respects α (follow δ (fst (step i b (side b (fate α f ((i , false) ∷ δ) l) (fate α f ((i , true) ∷ δ) r)))))
    by false e f = respects-fate α f _ l (respects-more α δ i false e h)
    by true  e f = respects-fate α f _ r (respects-more α δ i true e h)
    go : (c : Maybe Bool) (f : Nat) → Respects α (follow δ (fst (fateC α c f δ i l r)))
    go (just false) f       = respects-fate α f δ l h
    go (just true)  f       = respects-fate α f δ r h
    go nothing      zero    = h
    go nothing      (suc f) = by (α i) refl f

  of-marked : (φ : Decisions → Bool) (δ : Decisions) (es : List (End A)) (x : Marked A) → x ∈ marked φ δ es → fst x ≡ φ (follow δ (fst (snd x)))
  of-marked φ δ (e ∷ es) x (inl refl) = refl
  of-marked φ δ (e ∷ es) x (inr q)    = of-marked φ δ es x q

  unmark-marked : (φ : Decisions → Bool) (δ : Decisions) (es : List (End A)) → map snd (marked φ δ es) ≡ es
  unmark-marked φ δ []       = refl
  unmark-marked φ δ (e ∷ es) = cong (e ∷_) (unmark-marked φ δ es)

  of-later : (i : ID) (b : Bool) (es : List (Marked A)) (x : Marked A) → x ∈ map (later i b) es → Σ (Marked A) λ y → (y ∈ es) × (later i b y ≡ x)
  of-later i b (y ∷ es) x (inl e) = y , inl refl , e
  of-later i b (y ∷ es) x (inr q) = let z , j , e = of-later i b es x q in z , inr j , e

  first-bit : End A → Bool
  first-bit ([] , _)          = false
  first-bit ((_ , b) ∷ _ , _) = b

  rest : End A → End A
  rest ([] , k)    = [] , k
  rest (_ ∷ r , k) = r , k

  rest-of : {i : ID} {b : Bool} {y x : Marked A} → later i b y ≡ x → snd y ≡ rest (snd x)
  rest-of refl = refl

  bit-of : {i : ID} {b : Bool} {y x : Marked A} → later i b y ≡ x → b ≡ first-bit (snd x)
  bit-of refl = refl

  if-fails : (b : Bool) (v : A) → (b ≡ true → ⊥) → if-holds b v ≡ nothing
  if-fails true  v h = ⊥-elim (h refl)
  if-fails false v h = refl

-- An assignment whose own path ends at a mark `false` has no result.
no-result : (f : Nat) (δ : Decisions) (p : Plan A) (α : ID → Bool) → Respects α δ → (x : Marked A) → x ∈ checked f δ p → fst x ≡ false → snd x ≡ fate α f δ (tree p)
          → result-under α p ≡ nothing
no-result f δ (block n ks gs g) α h x q e own = if-fails (satisfies n gs (draws n α ks)) _ λ s → true≢false
  (trans (sym (feasible-if n ks gs α (follow δ (fst (fate α f δ (program n ks gs g)))) (respects-fate α f δ (program n ks gs g) h) s)) (trans (cong (λ z → feasible n ks gs (follow δ (fst z))) (sym own)) (trans (sym (of-marked (feasible n ks gs) δ _ x q)) e)))
no-result {A} f δ (split i p q) α h x j e own = go (decided i δ) refl f j own
  where
  go : (c : Maybe Bool) → decided i δ ≡ c → (f : Nat) → x ∈ checkedC c f δ i p q → snd x ≡ fateC α c f δ i (tree p) (tree q) → side (α i) (result-under α p) (result-under α q) ≡ nothing
  go (just false) u f       j own = trans (cong (λ b → side b (result-under α p) (result-under α q)) (h i false u)) (no-result f δ p α h x j e own)
  go (just true)  u f       j own = trans (cong (λ b → side b (result-under α p) (result-under α q)) (h i true u)) (no-result f δ q α h x j e own)
  go nothing      u zero    (inl z) own = ⊥-elim (true≢false (trans (cong fst z) e))
  go nothing      u zero    (inr ()) own
  go nothing      u (suc f) j own = by (∈-++⁻ (map (later i false) (checked f _ p)) j) (α i) refl
    where
    target : Bool → End A
    target b = side b (fate α f ((i , false) ∷ δ) (tree p)) (fate α f ((i , true) ∷ δ) (tree q))
    by : (x ∈ map (later i false) (checked f _ p)) ⊎ (x ∈ map (later i true) (checked f _ q)) → (b : Bool) → α i ≡ b → side b (result-under α p) (result-under α q) ≡ nothing
    by (inl k) b v = let y , l , z = of-later i false (checked f _ p) x k in left b v y l z
      where
      left : (b : Bool) → α i ≡ b → (y : Marked A) → y ∈ checked f _ p → later i false y ≡ x → side b (result-under α p) (result-under α q) ≡ nothing
      left false v y l z = no-result f _ p α (respects-more α δ i false v h) y l (trans (cong fst z) e) (trans (rest-of z) (trans (cong rest own) (cong target v)))
      left true  v y l z = ⊥-elim (true≢false (trans (sym v) (trans (sym (cong first-bit own)) (sym (bit-of z)))))
    by (inr k) b v = let y , l , z = of-later i true (checked f _ q) x k in right b v y l z
      where
      right : (b : Bool) → α i ≡ b → (y : Marked A) → y ∈ checked f _ q → later i true y ≡ x → side b (result-under α p) (result-under α q) ≡ nothing
      right true  v y l z = no-result f _ q α (respects-more α δ i true v h) y l (trans (cong fst z) e) (trans (rest-of z) (trans (cong rest own) (cong target v)))
      right false v y l z = ⊥-elim (true≢false (trans (bit-of z) (trans (cong first-bit own) v)))

-- The marks are beside the search's own ends, whatever they say.
private
  map-++ : (g : A → B) (xs ys : List A) → map g (xs ++ ys) ≡ map g xs ++ map g ys
  map-++ g []       ys = refl
  map-++ g (x ∷ xs) ys = cong (g x ∷_) (map-++ g xs ys)

  two : {xs xs′ ys ys′ : List A} → xs ≡ xs′ → ys ≡ ys′ → xs ++ ys ≡ xs′ ++ ys′
  two refl refl = refl

  unmark-later : (i : ID) (b : Bool) (es : List (Marked A)) → map snd (map (later i b) es) ≡ map (step i b) (map snd es)
  unmark-later i b []       = refl
  unmark-later i b (x ∷ es) = cong (step i b (snd x) ∷_) (unmark-later i b es)

same-ends : (f : Nat) (δ : Decisions) (p : Plan A) → map snd (checked f δ p) ≡ ends f δ (tree p)
same-ends f δ (block n ks gs g) = unmark-marked (feasible n ks gs) δ _
same-ends {A} f δ (split i p q) = go (decided i δ) f
  where
  go : (c : Maybe Bool) (f : Nat) → map snd (checkedC c f δ i p q) ≡ endsC c f δ i (tree p) (tree q)
  go (just false) f       = same-ends f δ p
  go (just true)  f       = same-ends f δ q
  go nothing      zero    = refl
  go nothing      (suc f) = trans (map-++ snd (map (later i false) (checked f _ p)) _) (two
    (trans (unmark-later i false (checked f _ p)) (cong (map (step i false)) (same-ends f _ p))) (trans (unmark-later i true (checked f _ q)) (cong (map (step i true)) (same-ends f _ q))))

-- So the status, too, is the one of the search.
same-status : (f : Nat) (δ : Decisions) (p : Plan A) → ends-status (map snd (checked f δ p)) ≡ status (search f δ (tree p))
same-status f δ p = trans (cong ends-status (same-ends f δ p)) (cong status (sym (searched f δ (tree p))))

in-checked : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (p : Plan A) → Covers m ws δ (tree p)
           → (fst (checked-interval m ws f δ p) ≤ final m ws δ (tree p)) × (final m ws δ (tree p) ≤ snd (checked-interval m ws f δ p))
in-checked {A} m ws f δ p h = between m ws δ (tree p) h f (checked f δ p) (same-ends f δ p) honest
  where
  inside : (es : List (Marked A)) (x : Marked A) → x ∈ es → snd x ∈ map snd es
  inside (y ∷ es) x (inl refl) = inl refl
  inside (y ∷ es) x (inr q)    = inr (inside es x q)
  honest : Honest m ws δ (tree p) h f (checked f δ p)
  honest x q e ρ c = trans (runs-tree (assigned m ws δ ρ) p) (no-result f δ p (assigned m ws δ ρ) (assigned-respects m ws δ ρ (from (place m ws ρ f δ (tree p) h) (snd x , j , c))) x q e (own m ws ρ δ f δ (tree p) h (snd x) j c))
    where j = subst (snd x ∈_) (same-ends f δ p) (inside (checked f δ p) x q)

------------------------------------------------------------------------
-- 4. More fuel never widens an interval.

private
  least-++ : (m : Nat) (ws : Keys m) (δ : Decisions) (es fs : List (Marked A)) → least m ws δ (es ++ fs) ≡ least m ws δ es + least m ws δ fs
  least-++ m ws δ []             fs = refl
  least-++ m ws δ ((b , e) ∷ es) fs = trans (cong (sure (snd e) (weight m ws δ e) +_) (least-++ m ws δ es fs)) (sym (+-assoc (sure (snd e) (weight m ws δ e)) _ _))

  most-++ : (m : Nat) (ws : Keys m) (δ : Decisions) (es fs : List (Marked A)) → most m ws δ (es ++ fs) ≡ most m ws δ es + most m ws δ fs
  most-++ m ws δ []             fs = refl
  most-++ m ws δ ((b , e) ∷ es) fs = trans (cong (possible b (snd e) (weight m ws δ e) +_) (most-++ m ws δ es fs)) (sym (+-assoc (possible b (snd e) (weight m ws δ e)) _ _))

  least-later : (m : Nat) (ws : Keys m) (δ : Decisions) (i : ID) (b : Bool) (es : List (Marked A)) → least m ws δ (map (later i b) es) ≡ least m ws ((i , b) ∷ δ) es
  least-later m ws δ i b []             = refl
  least-later m ws δ i b ((c , e) ∷ es) = cong (sure (snd e) (weight m ws ((i , b) ∷ δ) e) +_) (least-later m ws δ i b es)

  most-later : (m : Nat) (ws : Keys m) (δ : Decisions) (i : ID) (b : Bool) (es : List (Marked A)) → most m ws δ (map (later i b) es) ≡ most m ws ((i , b) ∷ δ) es
  most-later m ws δ i b []             = refl
  most-later m ws δ i b ((c , e) ∷ es) = cong (possible c (snd e) (weight m ws ((i , b) ∷ δ) e) +_) (most-later m ws δ i b es)

  -- Both sides of a paid split, each with its own decisions
  least-sides : (m : Nat) (ws : Keys m) (δ : Decisions) (i : ID) (es fs : List (Marked A))
              → least m ws δ (map (later i false) es ++ map (later i true) fs) ≡ least m ws ((i , false) ∷ δ) es + least m ws ((i , true) ∷ δ) fs
  least-sides m ws δ i es fs = trans (least-++ m ws δ (map (later i false) es) _) (plus (least-later m ws δ i false es) (least-later m ws δ i true fs))

  most-sides : (m : Nat) (ws : Keys m) (δ : Decisions) (i : ID) (es fs : List (Marked A))
             → most m ws δ (map (later i false) es ++ map (later i true) fs) ≡ most m ws ((i , false) ∷ δ) es + most m ws ((i , true) ∷ δ) fs
  most-sides m ws δ i es fs = trans (most-++ m ws δ (map (later i false) es) _) (plus (most-later m ws δ i false es) (most-later m ws δ i true fs))

  -- The marks of a tree, seen from above a split
  marked-sides : (φ : Decisions → Bool) (δ : Decisions) (i : ID) (es fs : List (End A))
               → marked φ δ (map (step i false) es ++ map (step i true) fs) ≡ map (later i false) (marked φ ((i , false) ∷ δ) es) ++ map (later i true) (marked φ ((i , true) ∷ δ) fs)
  marked-sides φ δ i []       []       = refl
  marked-sides φ δ i []       (f ∷ fs) = cong ((φ (follow ((i , true) ∷ δ) (fst f)) , step i true f) ∷_) (marked-sides φ δ i [] fs)
  marked-sides φ δ i (e ∷ es) fs       = cong ((φ (follow ((i , false) ∷ δ) (fst e)) , step i false e) ∷_) (marked-sides φ δ i es fs)

  -- At most the whole weight, whatever the marks say
  most-whole : (m : Nat) (ws : Keys m) (δ : Decisions) (t : Tree A) (h : Covers m ws δ t) (f : Nat) (es : List (Marked A)) → map snd es ≡ ends f δ t → most m ws δ es ≤ two^ (need m δ ws)
  most-whole {A} m ws δ t h f es e = ≤-at (most m ws δ es) (trans (two^-power (need m δ ws)) (trans (sym (counted m ws δ t h f)) (cong (total m ws δ t h f) (sym e)))) (go es)
    where
    go : (es : List (Marked A)) → most m ws δ es ≤ total m ws δ t h f (map snd es)
    go []             = tt
    go ((b , e) ∷ es) = ≤-plus (possible b (snd e) (weight m ws δ e)) (power (need m (follow δ (fst e)) ws)) _ _ (≤-at (possible b (snd e) (weight m ws δ e)) (sym (two^-power (need m (follow δ (fst e)) ws))) (here b (snd e) (weight m ws δ e))) (go es)
      where
      here : (b : Bool) (k : Kind _) (n : Nat) → possible b k n ≤ n
      here b (won _) n = ≤-refl n
      here b lost    n = tt
      here b halted  n = if-≤ b n

  most-nothing : (m : Nat) (ws : Keys m) (δ : Decisions) (es : List (Marked A)) → ((x : Marked A) → x ∈ es → possible (fst x) (snd (snd x)) (weight m ws δ (snd x)) ≡ 0) → most m ws δ es ≡ 0
  most-nothing m ws δ []       h = refl
  most-nothing m ws δ (x ∷ es) h = plus (h x (inl refl)) (most-nothing m ws δ es λ y q → h y (inr q))

-- A mark that can go from true to false along a path, but not back
Falling : (Decisions → Bool) → Set
Falling φ = (δ : Decisions) (i : ID) (b : Bool) → decided i δ ≡ nothing → φ ((i , b) ∷ δ) ≡ true → φ δ ≡ true

-- and that is true wherever a path succeeds
Sees : (Decisions → Bool) → Decisions → Tree A → Set
Sees {A} φ δ t = (f : Nat) (r : Route) (v : A) → (r , won v) ∈ ends f δ t → φ (follow δ r) ≡ true

private
  back-up : (φ : Decisions → Bool) → Falling φ → (f : Nat) (δ : Decisions) (t : Tree A) (e : End A) → e ∈ ends f δ t → φ (follow δ (fst e)) ≡ true → φ δ ≡ true
  back-up φ d f δ (ret v)        e (inl q) k = trans (cong (λ x → φ (follow δ (fst x))) q) k
  back-up φ d f δ fail           e (inl q) k = trans (cong (λ x → φ (follow δ (fst x))) q) k
  back-up {A} φ d f δ (choice i l r) e q k = go (decided i δ) refl f q
    where
    above : (b : Bool) → decided i δ ≡ nothing → (f : Nat) (t : Tree A) → e ∈ map (step i b) (ends f ((i , b) ∷ δ) t) → φ δ ≡ true
    above b u f t q = let y , j , z = to (map-in (step i b) (ends f ((i , b) ∷ δ) t) e) q in d δ i b u (back-up φ d f ((i , b) ∷ δ) t y j (trans (cong (λ x → φ (follow δ (fst x))) z) k))
    go : (c : Maybe Bool) → decided i δ ≡ c → (f : Nat) → e ∈ endsC c f δ i l r → φ δ ≡ true
    go (just false) u f       q         = back-up φ d f δ l e q k
    go (just true)  u f       q         = back-up φ d f δ r e q k
    go nothing      u zero    (inl z)   = trans (cong (λ x → φ (follow δ (fst x))) z) k
    go nothing      u (suc f) q with ∈-++⁻ (map (step i false) (ends f _ l)) q
    ... | inl q = above false u f l q
    ... | inr q = above true u f r q

  sees-left : (φ : Decisions → Bool) (δ : Decisions) (i : ID) (l r : Tree A) → decided i δ ≡ nothing → Sees φ δ (choice i l r) → Sees φ ((i , false) ∷ δ) l
  sees-left φ δ i l r u s f q v m = s (suc f) ((i , false) ∷ q) v (subst (λ c → ((i , false) ∷ q , won v) ∈ endsC c (suc f) δ i l r) (sym u) (∈-++ˡ (map (step i false) (ends f _ l)) (stepped (ends f _ l) m)))
    where
    stepped : (xs : List (End _)) → (q , won v) ∈ xs → ((i , false) ∷ q , won v) ∈ map (step i false) xs
    stepped (x ∷ xs) (inl e) = inl (cong (step i false) e)
    stepped (x ∷ xs) (inr m) = inr (stepped xs m)

  sees-right : (φ : Decisions → Bool) (δ : Decisions) (i : ID) (l r : Tree A) → decided i δ ≡ nothing → Sees φ δ (choice i l r) → Sees φ ((i , true) ∷ δ) r
  sees-right φ δ i l r u s f q v m = s (suc f) ((i , true) ∷ q) v (subst (λ c → ((i , true) ∷ q , won v) ∈ endsC c (suc f) δ i l r) (sym u) (∈-++ʳ (map (step i false) (ends f _ l)) (stepped (ends f _ r) m)))
    where
    stepped : (xs : List (End _)) → (q , won v) ∈ xs → ((i , true) ∷ q , won v) ∈ map (step i true) xs
    stepped (x ∷ xs) (inl e) = inl (cong (step i true) e)
    stepped (x ∷ xs) (inr m) = inr (stepped xs m)

-- One unit more, for marks that fall: for the basic interval, and inside one block
fewer : (m : Nat) (ws : Keys m) (φ : Decisions → Bool) → Falling φ → (f : Nat) (δ : Decisions) (t : Tree A) → Covers m ws δ t → Sees φ δ t
      → most m ws δ (marked φ δ (ends (suc f) δ t)) ≤ most m ws δ (marked φ δ (ends f δ t))
fewer m ws φ d f δ (ret v)        h s = ≤-refl (most m ws δ (marked φ δ (([] , won v) ∷ [])))
fewer m ws φ d f δ fail           h s = tt
fewer {A} m ws φ d f δ (choice i l r) h s = go (decided i δ) refl f h (λ q g v → s g q v)
  where
  go : (c : Maybe Bool) → decided i δ ≡ c → (f : Nat) → CoversC c m ws δ i l r → ((q : Route) (g : Nat) (v : A) → (q , won v) ∈ endsC (decided i δ) g δ i l r → φ (follow δ q) ≡ true)
     → most m ws δ (marked φ δ (endsC c (suc f) δ i l r)) ≤ most m ws δ (marked φ δ (endsC c f δ i l r))
  go (just false) u f h s = fewer m ws φ d f δ l h λ g q v k → s q g v (subst (λ c → (q , won v) ∈ endsC c g δ i l r) (sym u) k)
  go (just true)  u f h s = fewer m ws φ d f δ r h λ g q v k → s q g v (subst (λ c → (q , won v) ∈ endsC c g δ i l r) (sym u) k)
  go nothing u (suc f) (n , h , k) s = ≤-as (sides (suc f)) (sides f)
    (≤-plus (most m ws ((i , false) ∷ δ) (marked φ _ (ends (suc f) _ l))) (most m ws ((i , false) ∷ δ) (marked φ _ (ends f _ l))) _ _
      (fewer m ws φ d f _ l h (sees-left φ δ i l r u λ g q v → s q g v)) (fewer m ws φ d f _ r k (sees-right φ δ i l r u λ g q v → s q g v)))
    where
    sides : (f : Nat) → most m ws δ (marked φ δ (map (step i false) (ends f _ l) ++ map (step i true) (ends f _ r)))
                      ≡ most m ws ((i , false) ∷ δ) (marked φ _ (ends f _ l)) + most m ws ((i , true) ∷ δ) (marked φ _ (ends f _ r))
    sides f = trans (cong (most m ws δ) (marked-sides φ δ i (ends f _ l) (ends f _ r))) (most-sides m ws δ i (marked φ _ (ends f _ l)) (marked φ _ (ends f _ r)))
  go nothing u zero h s = here (φ δ) refl
    where
    E = endsC nothing 1 δ i l r
    in-tree : {x : End A} → x ∈ E → x ∈ ends 1 δ (choice i l r)
    in-tree {x} = subst (λ c → x ∈ endsC c 1 δ i l r) (sym u)
    whole : Covers m ws δ (choice i l r)
    whole = subst (λ c → CoversC c m ws δ i l r) (sym u) h
    here : (b : Bool) → φ δ ≡ b → most m ws δ (marked φ δ E) ≤ most {A = A} m ws δ ((φ δ , [] , halted) ∷ [])
    here true  e = ≤-at (most m ws δ (marked φ δ E)) (trans (cong (λ b → possible b (halted {A = A}) (two^ (need m δ ws)) + 0) e) (+-zero (two^ (need m δ ws))))
      (most-whole m ws δ (choice i l r) whole 1 (marked φ δ E) (trans (unmark-marked φ δ E) (cong (λ c → endsC c 1 δ i l r) (sym u))))
      where
      +-zero : (n : Nat) → n + 0 ≡ n
      +-zero zero    = refl
      +-zero (suc n) = cong suc (+-zero n)
    here false e = ≤-as (most-nothing m ws δ (marked φ δ E) λ x q → none x (of-marked φ δ E x q) (in-tree (subst (snd x ∈_) (unmark-marked φ δ E) (inside (marked φ δ E) x q)))) refl tt
      where
      inside : (es : List (Marked A)) (x : Marked A) → x ∈ es → snd x ∈ map snd es
      inside []       x ()
      inside (y ∷ es) x (inl z) = inl (cong snd z)
      inside (y ∷ es) x (inr q) = inr (inside es x q)
      never : (x : End A) → x ∈ ends 1 δ (choice i l r) → φ (follow δ (fst x)) ≡ true → ⊥
      never x q k = true≢false (trans (sym (back-up φ d 1 δ (choice i l r) x q k)) e)
      none : (x : Marked A) → fst x ≡ φ (follow δ (fst (snd x))) → snd x ∈ ends 1 δ (choice i l r) → possible (fst x) (snd (snd x)) (weight m ws δ (snd x)) ≡ 0
      none (b , q , won v)  z j = ⊥-elim (never (q , won v) j (s q 1 v j))
      none (b , q , lost)   z j = refl
      none (true , q , halted)  z j = ⊥-elim (never (q , halted) j (sym z))
      none (false , q , halted) z j = refl

more-sure : (m : Nat) (ws : Keys m) (φ ψ : Decisions → Bool) (f : Nat) (δ : Decisions) (t : Tree A) → least m ws δ (marked φ δ (ends f δ t)) ≤ least m ws δ (marked ψ δ (ends (suc f) δ t))
more-sure m ws φ ψ f δ (ret v)        = ≤-refl (least m ws δ (marked φ δ (([] , won v) ∷ [])))
more-sure m ws φ ψ f δ fail           = tt
more-sure {A} m ws φ ψ f δ (choice i l r) = go (decided i δ) f
  where
  sides : (φ : Decisions → Bool) (f : Nat) → least m ws δ (marked φ δ (map (step i false) (ends f _ l) ++ map (step i true) (ends f _ r)))
        ≡ least m ws ((i , false) ∷ δ) (marked φ _ (ends f _ l)) + least m ws ((i , true) ∷ δ) (marked φ _ (ends f _ r))
  sides φ f = trans (cong (least m ws δ) (marked-sides φ δ i (ends f _ l) (ends f _ r))) (least-sides m ws δ i (marked φ _ (ends f _ l)) (marked φ _ (ends f _ r)))
  go : (c : Maybe Bool) (f : Nat) → least m ws δ (marked φ δ (endsC c f δ i l r)) ≤ least m ws δ (marked ψ δ (endsC c (suc f) δ i l r))
  go (just false) f       = more-sure m ws φ ψ f δ l
  go (just true)  f       = more-sure m ws φ ψ f δ r
  go nothing      zero    = tt
  go nothing      (suc f) = ≤-as (sides φ f) (sides ψ (suc f)) (≤-plus (least m ws ((i , false) ∷ δ) (marked φ _ (ends f _ l))) (least m ws ((i , false) ∷ δ) (marked ψ _ (ends (suc f) _ l))) _ _
    (more-sure m ws φ ψ f _ l) (more-sure m ws φ ψ f _ r))

------------------------------------------------------------------------
-- The basic interval

private
  as-marked : (δ : Decisions) (es : List (End A)) → plain es ≡ marked (λ _ → true) δ es
  as-marked δ []       = refl
  as-marked δ (e ∷ es) = cong ((true , e) ∷_) (as-marked δ es)

nested : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) → Covers m ws δ t
       → (fst (interval m ws f δ t) ≤ fst (interval m ws (suc f) δ t)) × (snd (interval m ws (suc f) δ t) ≤ snd (interval m ws f δ t))
nested m ws f δ t h = ≤-as (cong (least m ws δ) (as-marked δ (ends f δ t))) (cong (least m ws δ) (as-marked δ (ends (suc f) δ t))) (more-sure m ws _ _ f δ t)
                    , ≤-as (cong (most m ws δ) (as-marked δ (ends (suc f) δ t))) (cong (most m ws δ) (as-marked δ (ends f δ t))) (fewer m ws (λ _ → true) (λ _ _ _ _ _ → refl) f δ t h λ _ _ _ _ → refl)

------------------------------------------------------------------------
-- The interval with checked blocks

private
  -- A solution under more decisions is one under fewer.
  feasible-falls : (n : Nat) (ks : Keys n) (gs : Guards n) → Falling (feasible n ks gs)
  feasible-falls n ks gs δ i b u e = let ρ , q = a-member (solved n ((i , b) ∷ δ) ks gs) e ; c , s = of-solved n ((i , b) ∷ δ) ks gs ρ q in
    some-in (solved n δ ks gs) ρ (in-solved n δ ks gs ρ (less n δ ks ρ i b u c) s)

  if-just : (b : Bool) (v w : A) → if-holds b v ≡ just w → b ≡ true
  if-just true  v w e = refl
  if-just false v w ()

  feasible-sees : (m : Nat) (ws : Keys m) (δ : Decisions) (n : Nat) (ks : Keys n) (gs : Guards n) (g : Bits n → A) → Covers m ws δ (program n ks gs g) → Sees (feasible n ks gs) δ (program n ks gs g)
  feasible-sees m ws δ n ks gs g h f r v q = let ρ , own , ok , ends-so = won-row m ws δ (program n ks gs g) h f r v q ; α = assigned m ws δ ρ in
    trans (cong (λ e → feasible n ks gs (follow δ (fst e))) own)
      (feasible-if n ks gs α (follow δ (fst (fate α f δ (program n ks gs g)))) (respects-fate α f δ (program n ks gs g) ok) (if-just (satisfies n gs (draws n α ks)) (g (draws n α ks)) v (trans (sym (runs-tree α (block n ks gs g))) ends-so)))

checked-nested : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (p : Plan A) → Covers m ws δ (tree p)
               → (fst (checked-interval m ws f δ p) ≤ fst (checked-interval m ws (suc f) δ p)) × (snd (checked-interval m ws (suc f) δ p) ≤ snd (checked-interval m ws f δ p))
checked-nested m ws f δ (block n ks gs g) h = more-sure m ws (feasible n ks gs) (feasible n ks gs) f δ (program n ks gs g)
                                            , fewer m ws (feasible n ks gs) (feasible-falls n ks gs) f δ (program n ks gs g) h (feasible-sees m ws δ n ks gs g h)
checked-nested {A} m ws f δ (split i p q) h = go (decided i δ) refl f h
  where
  go : (c : Maybe Bool) → decided i δ ≡ c → (f : Nat) → CoversC c m ws δ i (tree p) (tree q)
     → (least m ws δ (checkedC c f δ i p q) ≤ least m ws δ (checkedC c (suc f) δ i p q)) × (most m ws δ (checkedC c (suc f) δ i p q) ≤ most m ws δ (checkedC c f δ i p q))
  go (just false) u f h = checked-nested m ws f δ p h
  go (just true)  u f h = checked-nested m ws f δ q h
  go nothing u zero h = tt , ≤-at (most m ws δ (checkedC nothing 1 δ i p q)) (+-zero (two^ (need m δ ws)))
    (most-whole m ws δ (tree (split i p q)) (subst (λ c → CoversC c m ws δ i (tree p) (tree q)) (sym u) h) 1 (checkedC nothing 1 δ i p q) (trans (cong (λ c → map snd (checkedC c 1 δ i p q)) (sym u)) (same-ends 1 δ (split i p q))))
    where
    +-zero : (n : Nat) → n + 0 ≡ n
    +-zero zero    = refl
    +-zero (suc n) = cong suc (+-zero n)
  go nothing u (suc f) (n , h , k) = let a , b = checked-nested m ws f _ p h ; c , d = checked-nested m ws f _ q k in
      ≤-as (least-sides m ws δ i (P f) (Q f)) (least-sides m ws δ i (P (suc f)) (Q (suc f))) (≤-plus (least m ws _ (P f)) (least m ws _ (P (suc f))) _ _ a c)
    , ≤-as (most-sides m ws δ i (P (suc f)) (Q (suc f))) (most-sides m ws δ i (P f) (Q f)) (≤-plus (most m ws _ (P (suc f))) (most m ws _ (P f)) _ _ b d)
    where
    P Q : Nat → List (Marked A)
    P f = checked f ((i , false) ∷ δ) p
    Q f = checked f ((i , true) ∷ δ) q

------------------------------------------------------------------------
-- 5. The checked interval lies in the basic one. Without a stopped path both are one number.

private
  sure-only : (m : Nat) (ws : Keys m) (δ : Decisions) (es : List (Marked A)) → least m ws δ es ≡ least m ws δ (plain (map snd es))
  sure-only m ws δ []             = refl
  sure-only m ws δ ((b , e) ∷ es) = cong (sure (snd e) (weight m ws δ e) +_) (sure-only m ws δ es)

  no-more : (m : Nat) (ws : Keys m) (δ : Decisions) (es : List (Marked A)) → most m ws δ es ≤ most m ws δ (plain (map snd es))
  no-more m ws δ []             = tt
  no-more m ws δ ((b , e) ∷ es) = ≤-plus (possible b (snd e) (weight m ws δ e)) (possible true (snd e) (weight m ws δ e)) _ _ (here b (snd e) (weight m ws δ e)) (no-more m ws δ es)
    where
    here : (b : Bool) (k : Kind _) (n : Nat) → possible b k n ≤ possible true k n
    here b (won _) n = ≤-refl n
    here b lost    n = tt
    here b halted  n = if-≤ b n

tighter : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (p : Plan A)
        → (fst (checked-interval m ws f δ p) ≡ fst (interval m ws f δ (tree p))) × (snd (checked-interval m ws f δ p) ≤ snd (interval m ws f δ (tree p)))
tighter m ws f δ p = trans (sure-only m ws δ (checked f δ p)) (cong (λ es → least m ws δ (plain es)) (same-ends f δ p))
                   , ≤-at (most m ws δ (checked f δ p)) (cong (λ es → most m ws δ (plain es)) (sym (same-ends f δ p))) (no-more m ws δ (checked f δ p))

settled : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) → Exhausted (status (search f δ t)) → fst (interval m ws f δ t) ≡ snd (interval m ws f δ t)
settled m ws f δ t x = go (ends f δ t) (subst (λ o → Exhausted (status o)) (searched f δ t) x)
  where
  go : (es : List (End _)) → Exhausted (ends-status es) → least m ws δ (plain es) ≡ most m ws δ (plain es)
  go []                  x = refl
  go ((r , won v) ∷ es)  x = cong (weight m ws δ (r , won v) +_) (go es x)
  go ((r , lost) ∷ es)   x = go es x
  go ((r , halted) ∷ es) ()
