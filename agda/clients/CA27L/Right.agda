{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27L: the insertions are right for every target, both bounds and all limits that don't
-- fall. The slice in the client's hands is the generated search's list for the last limit.
module CA27L.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (answers; status; _≤_; ≤-refl; ≤-suc)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic
open import CA13D.General using (size)
open import CA19H.Rule using (rule)
open import CA23N.Query using (result)
open import CA24H.Even
open import CA24H.Right using (answers-right; status-right; below-it; at-one-fuel; above-it)
open import CA27L.Insert

private
  nothing-more : {A : Set} (vs : List A) → vs ++ [] ≡ vs
  nothing-more []       = refl
  nothing-more (v ∷ vs) = cong (v ∷_) (nothing-more vs)

  before : (n : Nat) {k : Nat} → suc n ≤ k → n ≤ k
  before n {k} = ≤-trans n (suc n) k (≤-suc n n (≤-refl n))

  smaller-left : (m n : Nat) → m ≤ n → smaller m n ≡ m
  smaller-left m n l = cong (λ d → choose d m n) (test-true m n l)

  smaller-right : (m n : Nat) → suc n ≤ m → smaller m n ≡ n
  smaller-right m n l = cong (λ d → choose d m n) (test-false m n l)

  pair≡ : {x x′ y y′ : Nat} → x ≡ x′ → y ≡ y′ → (x , y) ≡ (x′ , y′)
  pair≡ {x} {x′} {y} e f = trans (cong (_, y) e) (cong (x′ ,_) f)

  -- A line of n + 1 pairs: the first one apart, or the last one
  first-apart : (n x y : Nat) → down n x y ≡ steps (suc n) x y
  first-apart zero    x y = refl
  first-apart (suc n) x y = cong ((x , y) ∷_) (first-apart n (x - 1) (suc y))

  last-apart : (n x y : Nat) → down n x y ≡ steps n x y ++ (x - n , n + y) ∷ []
  last-apart zero    x y = refl
  last-apart (suc n) x y = cong ((x , y) ∷_) (trans (last-apart n (x - 1) (suc y)) (cong (λ v → steps n (x - 1) (suc y) ++ v ∷ []) (pair≡ (one-less x n) (+-suc n y))))
    where
    one-less : (x n : Nat) → (x - 1) - n ≡ x - suc n
    one-less zero    zero    = refl
    one-less zero    (suc n) = refl
    one-less (suc x) n       = refl

  apply-nothing : (vs : List (Nat × Nat)) → apply nothing-new vs ≡ vs
  apply-nothing vs = refl

------------------------------------------------------------------------
-- From the pairs with a 0 to the whole line

private
  line-from : (t b c x : Nat) → top t b ≡ x → t - x ≤ c → pairs t b c ≡ down (smaller x (c - (t - x))) x (t - x)
  line-from t b c x refl l = cong (λ d → choose d (down (more-pairs t b c) (top t b) (t - top t b)) []) (test-true (t - top t b) c l)

ends-to-whole : (r b c : Nat) → apply (missing (suc r ≤ᵇ b) (suc r ≤ᵇ c) r b c) (zeros (suc r) b c) ≡ pairs (suc r) b c
ends-to-whole r b c = by (suc r ≤ᵇ b) (suc r ≤ᵇ c) (tested (suc r) b) (tested (suc r) c)
  where
  t = suc r
  none-left : t - t ≡ 0
  none-left = nothing-left t t (≤-refl t)
  by : (d e : Bool) → Means t b d → Means t c e → apply (missing d e r b c) (choose d ((t , 0) ∷ []) [] ++ choose e ((0 , t) ∷ []) []) ≡ pairs t b c
  by true  true  l k = sym (trans (line-from t b c t (smaller-left t b l) (subst (_≤ c) (sym none-left) tt))
    (trans (cong (λ y → down (smaller t (c - y)) t y) none-left) (trans (cong (λ n → down n t 0) (smaller-left t c k))
      (cong ((t , 0) ∷_) (trans (last-apart r r 1) (cong (λ v → steps r r 1 ++ v ∷ []) (pair≡ (nothing-left r r (≤-refl r)) (+-comm r 1))))))))
  by true  false l k = sym (trans (line-from t b c t (smaller-left t b l) (subst (_≤ c) (sym none-left) tt))
    (trans (cong (λ y → down (smaller t (c - y)) t y) none-left) (trans (cong (λ n → down n t 0) (smaller-right t c k))
      (trans (first-apart c t 0) (cong ((t , 0) ∷_) (sym (nothing-more (steps c r 1))))))))
  by false true  l k = sym (trans (line-from t b c b (smaller-right t b l) (difference-least t b c (≤-trans t c (b + c) k (more b c))))
    (trans (cong (λ n → down n b (t - b)) (smaller-left b (c - (t - b)) room)) (trans (last-apart b b (t - b))
      (cong (λ v → steps b b (t - b) ++ v ∷ []) (pair≡ (nothing-left b b (≤-refl b)) (restores t b (before b l)))))))
    where
    room : b ≤ c - (t - b)
    room = ≤-cancel (t - b) b (c - (t - b)) (subst (_≤ (t - b) + (c - (t - b))) (trans (sym (restores t b (before b l))) (+-comm b (t - b)))
      (subst (t ≤_) (sym (restores c (t - b) (difference-least t b c (≤-trans t c (b + c) k (more b c))))) k))
  by false false l k = nothing-more (pairs t b c)

------------------------------------------------------------------------
-- The slices in their order

data _≼_ : Paid → Paid → Set where
  same-slice : {p : Paid} → p ≼ p
  from-none  : {p : Paid} → none ≼ p
  to-whole   : ends ≼ whole

-- `paid` only grows.
paid-grows : (t b c f f′ : Nat) → f ≤ f′ → paid t b c f ≼ paid t b c f′
paid-grows zero b c f f′ l = by ((b + c) ≤ᵇ f) (tested (b + c) f)
  where
  by : (d : Bool) → Means (b + c) f d → choose d whole none ≼ paid zero b c f′
  by false _ = from-none
  by true  k = subst (λ d → whole ≼ choose d whole none) (sym (test-true (b + c) f′ (≤-trans (b + c) f f′ k l))) same-slice
paid-grows (suc r) b c f f′ l = by (suc (suc (b + c)) ≤ᵇ (f + t)) (tested (suc (suc (b + c))) (f + t))
  where
  t = suc r
  l′ : f + t ≤ f′ + t
  l′ = +-mono f f′ t t l (≤-refl t)
  by : (d : Bool) → Means (suc (suc (b + c))) (f + t) d → choose d whole (choose (suc (b + c) ≤ᵇ (f + t)) ends none) ≼ paid t b c f′
  by true  k = subst (λ d → whole ≼ choose d whole (choose (suc (b + c) ≤ᵇ (f′ + t)) ends none)) (sym (test-true (suc (suc (b + c))) (f′ + t) (≤-trans (suc (suc (b + c))) (f + t) (f′ + t) k l′))) same-slice
  by false _ = next (suc (b + c) ≤ᵇ (f + t)) (tested (suc (b + c)) (f + t))
    where
    next : (d : Bool) → Means (suc (b + c)) (f + t) d → choose d ends none ≼ paid t b c f′
    next false _ = from-none
    next true  k = subst (λ d → ends ≼ choose (suc (suc (b + c)) ≤ᵇ (f′ + t)) whole (choose d ends none)) (sym (test-true (suc (b + c)) (f′ + t) (≤-trans (suc (b + c)) (f + t) (f′ + t) k l′))) (last-one (suc (suc (b + c)) ≤ᵇ (f′ + t)))
      where
      last-one : (d : Bool) → ends ≼ choose d whole ends
      last-one true  = to-whole
      last-one false = same-slice

-- For the target 0 the middle slice doesn't occur.
Occurs : Paid → Nat → Set
Occurs ends zero = ⊥
Occurs _    _    = ⊤

occurs : (t b c f : Nat) → Occurs (paid t b c f) t
occurs zero    b c f = by ((b + c) ≤ᵇ f)
  where
  by : (d : Bool) → Occurs (choose d whole none) zero
  by true  = tt
  by false = tt
occurs (suc r) b c f = by (paid (suc r) b c f)
  where
  by : (p : Paid) → Occurs p (suc r)
  by none  = tt
  by ends  = tt
  by whole = tt

edit-right : (old new : Paid) (t b c : Nat) → old ≼ new → Occurs old t → apply (edit old new t b c) (listed old t b c) ≡ listed new t b c
edit-right none  new   t       b c _        _ = nothing-more (listed new t b c)
edit-right ends  ends  t       b c _        _ = refl
edit-right ends  whole (suc r) b c _        _ = ends-to-whole r b c
edit-right ends  whole zero    b c _        ()
edit-right ends  none  t       b c ()       _
edit-right whole whole t       b c _        _ = refl
edit-right whole none  t       b c ()       _
edit-right whole ends  t       b c ()       _

------------------------------------------------------------------------
-- One update of the generated search's answers

module _ (t b c : Nat) where

  slice : Nat → List (Nat × Nat)
  slice f = answers (result t b c f)

  update-right : (f f′ : Nat) → f ≤ f′ → apply (edit (paid t b c f) (paid t b c f′) t b c) (slice f) ≡ slice f′
  update-right f f′ l = trans (cong (apply (edit (paid t b c f) (paid t b c f′) t b c)) (answers-right t b c f))
    (trans (edit-right (paid t b c f) (paid t b c f′) t b c (paid-grows t b c f f′ l) (occurs t b c f)) (sym (answers-right t b c f′)))

  -- Limits that don't fall, from f on
  Rising : Nat → List Nat → Set
  Rising f []       = ⊤
  Rising f (l ∷ ls) = (f ≤ l) × Rising l ls

  last-limit : Nat → List Nat → Nat
  last-limit f []       = f
  last-limit f (l ∷ ls) = last-limit l ls

  -- After every sequence of updates the client has the search's list for the last limit.
  all-updates : (f : Nat) (ls : List Nat) → Rising f ls → kept (slice f) (asks (paid t b c f) t b c ls) ≡ slice (last-limit f ls)
  all-updates f []       _        = refl
  all-updates f (l ∷ ls) (k , ks) = trans (cong (λ vs → kept vs (asks (paid t b c l) t b c ls)) (update-right f l k)) (all-updates l ls ks)

  -- The status told with an update
  status-told : (limit : Nat) → rule b c limit ≡ status (result t b c limit)
  status-told limit = sym (status-right t b c limit)

  ----------------------------------------------------------------------
  -- The number of rows is as good a memory as the slice's name.

  private
    size-++ : {A : Set} (us vs : List A) → size (us ++ vs) ≡ size us + size vs
    size-++ []       vs = refl
    size-++ (u ∷ us) vs = cong suc (size-++ us vs)

    added : Edit → List (Nat × Nat)
    added (insert _ rows) = rows

    size-apply : (n : Nat) (rows vs : List (Nat × Nat)) → size (apply (insert n rows) vs) ≡ size rows + size vs
    size-apply zero    rows vs       = size-++ rows vs
    size-apply (suc n) rows []       = sym (+-zero (size rows))
    size-apply (suc n) rows (v ∷ vs) = trans (cong suc (size-apply n rows vs)) (sym (+-suc (size rows) (size vs)))

    nothing-added : (n : Nat) (rows vs : List (Nat × Nat)) → size rows ≡ 0 → apply (insert n rows) vs ≡ vs
    nothing-added zero    []       vs       e = refl
    nothing-added (suc n) []       []       e = refl
    nothing-added (suc n) []       (v ∷ vs) e = cong (v ∷_) (nothing-added n [] vs e)
    nothing-added n       (r ∷ rows) vs     ()

    alike : (f f′ : Nat) → f ≤ f′ → size (slice f) ≡ size (slice f′) → slice f ≡ slice f′
    alike f f′ l e = by (edit (paid t b c f) (paid t b c f′) t b c) (update-right f f′ l)
      where
      by : (d : Edit) → apply d (slice f) ≡ slice f′ → slice f ≡ slice f′
      by (insert n rows) q = trans (sym (nothing-added n rows (slice f) none-added)) q
        where
        none-added : size rows ≡ 0
        none-added = +-cancel (size (slice f)) (trans (+-comm (size (slice f)) (size rows)) (trans (sym (size-apply n rows (slice f))) (trans (cong size q) (trans (sym e) (sym (+-zero (size (slice f))))))))

  count-enough : (f f′ : Nat) → size (slice f) ≡ size (slice f′) → slice f ≡ slice f′
  count-enough f f′ e = by (f ≤ᵇ f′) (tested f f′)
    where
    by : (d : Bool) → Means f f′ d → slice f ≡ slice f′
    by true  l = alike f f′ l e
    by false l = sym (alike f′ f (before f′ l) (sym e))

  ----------------------------------------------------------------------
  -- Nothing less will do. If a memory tells the right insertion for one later limit, two
  -- limits with one memory have the same slice.

  needed : {M : Set} (keep : Nat → M) (next : M → Nat → Edit)
         → ((f limit : Nat) → f ≤ limit → apply (next (keep f) limit) (slice f) ≡ slice limit)
         → (f f′ : Nat) → keep f ≡ keep f′ → slice f ≡ slice f′
  needed keep next right f f′ e = count-enough f f′ (by (next (keep f) limit) refl)
    where
    limit = f + f′
    l : f ≤ limit
    l = subst (f ≤_) (+-comm f′ f) (more f′ f)
    by : (d : Edit) → next (keep f) limit ≡ d → size (slice f) ≡ size (slice f′)
    by (insert n rows) q = +-cancel (size rows) (trans (sym (size-apply n rows (slice f))) (trans (cong size here) (trans (cong size (sym there)) (size-apply n rows (slice f′)))))
      where
      here : apply (insert n rows) (slice f) ≡ slice limit
      here = trans (cong (λ d → apply d (slice f)) (sym q)) (right f limit l)
      there : apply (insert n rows) (slice f′) ≡ slice limit
      there = trans (cong (λ d → apply d (slice f′)) (trans (sym q) (cong (λ m → next m limit) e))) (right f′ limit (more f f′))

------------------------------------------------------------------------
-- Which slices occur, for a target above 0 that the bounds allow: each of the three

module _ (r b c : Nat) (l : suc r ≤ b + c) where
  private
    t = suc r
    m = suc (b + c) - t
    exact : m + t ≡ suc (b + c)
    exact = trans (+-comm m t) (restores (suc (b + c)) t (≤-suc t (b + c) l))

  occurs-none : slice t b c 0 ≡ []
  occurs-none = below-it r b c 0 l

  occurs-ends : slice t b c m ≡ zeros t b c
  occurs-ends = at-one-fuel r b c m exact

  occurs-whole : slice t b c (suc m) ≡ pairs t b c
  occurs-whole = above-it r b c (suc m) (reflexive (cong suc (sym exact)))

-- Above both bounds together there is no solution, and one slice.
never-any : (t b c f : Nat) → suc (b + c) ≤ t → slice t b c f ≡ []
never-any (suc r) b c f l = trans (answers-right t b c f) (by (paid t b c f))
  where
  t = suc r
  over-b : suc b ≤ t
  over-b = ≤-trans (suc b) (suc (b + c)) t (subst (b ≤_) (+-comm c b) (more c b)) l
  over-c : suc c ≤ t
  over-c = ≤-trans (suc c) (suc (b + c)) t (more b c) l
  high : suc c ≤ t - top t b
  high = subst (λ x → suc c ≤ t - x) (sym (smaller-right t b over-b)) (≤-cancel b (suc c) (t - b) (subst (_≤ b + (t - b)) (sym (+-suc b c)) (subst (suc (b + c) ≤_) (sym (restores t b (before b over-b))) l)))
  by : (p : Paid) → listed p t b c ≡ []
  by none  = refl
  by ends  = trans (cong (λ d → choose d ((t , 0) ∷ []) [] ++ choose (t ≤ᵇ c) ((0 , t) ∷ []) []) (test-false t b over-b)) (cong (λ d → choose d ((0 , t) ∷ []) []) (test-false t c over-c))
  by whole = cong (λ d → choose d (down (more-pairs t b c) (top t b) (t - top t b)) []) (test-false (t - top t b) c high)

------------------------------------------------------------------------
-- Rows from elsewhere

private
  is-right : (m n : Nat) → (m is n) ≡ true → m ≡ n
  is-right zero    zero    e = refl
  is-right zero    (suc n) ()
  is-right (suc m) zero    ()
  is-right (suc m) (suc n) e = cong suc (is-right m n e)

  is-self : (n : Nat) → (n is n) ≡ true
  is-self zero    = refl
  is-self (suc n) = is-self n

  both : (d e : Bool) → choose d e false ≡ true → (d ≡ true) × (e ≡ true)
  both true  e h = refl , h
  both false e ()

rows-right : (vs ws : List (Nat × Nat)) → same-rows vs ws ≡ true → vs ≡ ws
rows-right []             []             e = refl
rows-right []             (_ ∷ _)        ()
rows-right (_ ∷ _)        []             ()
rows-right ((x , y) ∷ vs) ((u , v) ∷ ws) e = by (both (x is u) _ e)
  where
  by : ((x is u) ≡ true) × (choose (y is v) (same-rows vs ws) false ≡ true) → (x , y) ∷ vs ≡ (u , v) ∷ ws
  by (e₁ , e′) = on (both (y is v) _ e′)
    where
    on : ((y is v) ≡ true) × (same-rows vs ws ≡ true) → (x , y) ∷ vs ≡ (u , v) ∷ ws
    on (e₂ , e₃) = trans (cong (_∷ vs) (pair≡ (is-right x u e₁) (is-right y v e₂))) (cong ((u , v) ∷_) (rows-right vs ws e₃))

rows-self : (vs : List (Nat × Nat)) → same-rows vs vs ≡ true
rows-self []             = refl
rows-self ((x , y) ∷ vs) = trans (cong (λ d → choose d (choose (y is y) (same-rows vs vs) false) false) (is-self x)) (trans (cong (λ d → choose d (same-rows vs vs) false) (is-self y)) (rows-self vs))

-- What is recognised is that slice, and may be updated.
recognised : (t b c : Nat) (vs : List (Nat × Nat)) (p : Paid) → recognise t b c vs ≡ just p → (vs ≡ listed p t b c) × Occurs p t
recognised t b c vs p = first (same-rows vs []) refl
  where
  Says : Maybe Paid → Set
  Says q = q ≡ just p → (vs ≡ listed p t b c) × Occurs p t
  name : Maybe Paid → Paid
  name nothing  = none
  name (just q) = q
  is : (q : Paid) → vs ≡ listed q t b c → Occurs q t → Says (just q)
  is q e o h = subst (λ q → (vs ≡ listed q t b c) × Occurs q t) (cong name h) (e , o)
  third : (r : Nat) → t ≡ r → Says (if-zeros r b c vs)
  third zero    _ ()
  third (suc r) k = by (same-rows vs (zeros (suc r) b c)) refl
    where
    by : (d : Bool) → same-rows vs (zeros (suc r) b c) ≡ d → Says (choose d (just ends) nothing)
    by true  e = is ends (subst (λ t → vs ≡ zeros t b c) (sym k) (rows-right vs (zeros (suc r) b c) e)) (subst (Occurs ends) (sym k) tt)
    by false e ()
  second : (d : Bool) → same-rows vs (pairs t b c) ≡ d → Says (choose d (just whole) (if-zeros t b c vs))
  second true  e = is whole (rows-right vs (pairs t b c) e) tt
  second false e = third t refl
  first : (d : Bool) → same-rows vs [] ≡ d → Says (choose d (just none) (choose (same-rows vs (pairs t b c)) (just whole) (if-zeros t b c vs)))
  first true  e = is none (rows-right vs [] e) tt
  first false e = second (same-rows vs (pairs t b c)) refl

-- Every slice of the search is recognised.
all-recognised : (t b c f : Nat) → Σ Paid λ p → recognise t b c (slice t b c f) ≡ just p
all-recognised t b c f = subst (λ vs → Σ Paid λ p → recognise t b c vs ≡ just p) (sym (answers-right t b c f)) (by (paid t b c f) (occurs t b c f))
  where
  Some : Maybe Paid → Set
  Some q = Σ Paid λ p → q ≡ just p
  chosen : (d : Bool) {q : Paid} {rest : Maybe Paid} → Some rest → Some (choose d (just q) rest)
  chosen true  {q} h = q , refl
  chosen false     h = h
  found : (d : Bool) {q : Paid} {rest : Maybe Paid} → d ≡ true → Some (choose d (just q) rest)
  found true  {q} e = q , refl
  found false     ()
  zeros-found : (t : Nat) → Occurs ends t → Some (if-zeros t b c (zeros t b c))
  zeros-found zero    ()
  zeros-found (suc r) o = found (same-rows (zeros (suc r) b c) (zeros (suc r) b c)) (rows-self (zeros (suc r) b c))
  by : (p : Paid) → Occurs p t → Some (recognise t b c (listed p t b c))
  by none  o = none , refl
  by ends  o = chosen (same-rows (zeros t b c) []) (chosen (same-rows (zeros t b c) (pairs t b c)) (zeros-found t o))
  by whole o = chosen (same-rows (pairs t b c) []) (found (same-rows (pairs t b c) (pairs t b c)) (rows-self (pairs t b c)))
