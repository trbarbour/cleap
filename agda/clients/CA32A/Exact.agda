{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32A, the theorems: what the guide's connector problem and its certified call return,
-- for ALL numbers t, b and c, every fuel and every budget of the solver. `x` short pieces and
-- `y` long ones fill a run of t if x + 4 * y is t.
--
--   `every-fuel`   the list, in its order, and the status, whether the search ends or is cut
--   `finished`     from the fuel b + c on it is the list of two nested loops
--   `needs-all`    with less fuel the search is cut, for every t
--   `returned≅`    which pairs a call returns, each in one place, by inequalities alone
module CA32A.Exact where

open import Agda.Builtin.Nat using (_-_; _*_; _==_)
open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import CA10F.Closed using (walk; Open)
open import CA10F.Exact using (down; down≅; ≤-prop)
open import CA11H.Direct using (downwards; when)
open import CA31A.Stock
open import CA31A.Same
open import CA31A.Controls using (loops)
open import CA32A.Loops
open import CA32A.Problems

------------------------------------------------------------------------
-- 1. The prices, by a product. The searched programs only add.

private
  +-assoc : (i j k : Nat) → ((i + j) + k) ≡ (i + (j + k))
  +-assoc zero    j k = refl
  +-assoc (suc i) j k = cong suc (+-assoc i j k)

  +0 : (m : Nat) → (m + 0) ≡ m
  +0 zero    = refl
  +0 (suc m) = cong suc (+0 m)

  -- `(y + (y + y)) + z` in the form that a product computes to
  three-and : (y z : Nat) → ((y + (y + y)) + z) ≡ (y + (y + (y + z)))
  three-and y z = trans (+-assoc y (y + y) z) (cong (y +_) (+-assoc y y z))

fit-times : (y : Nat) → fit-price y ≡ 3 * y
fit-times y = cong (λ z → y + (y + z)) (sym (+0 y))

joined-times : (y : Nat) → joined-price y ≡ 4 * y
joined-times y = trans (three-and y y) (cong (λ z → y + (y + (y + z))) (sym (+0 y)))

heavy-times : (y : Nat) → heavy-price y ≡ 5 * y
heavy-times y = trans (three-and y (y + y)) (cong (λ z → y + (y + (y + (y + z)))) (sym (+0 y)))

-- Loops with equal prices are equal.
same-loops : {p q : Nat → Nat} → ((y : Nat) → p y ≡ q y) → (t b c : Nat) → filled p t b c ≡ filled q t b c
same-loops h t b c = each≡ (downwards b) λ x → each≡ (downwards c) λ y → cong (λ z → when (t == (x + z)) (one (x , y))) (h y)

same-limited : {p q : Nat → Nat} → ((y : Nat) → p y ≡ q y) → (t b c fuel : Nat) → filled-in p t b c fuel ≡ filled-in q t b c fuel
same-limited h t b c fuel = each≡ (downwards b) λ x → each≡ (downwards c) λ y →
  cong (λ z → when ((questions b x + questions c y) fits fuel) (when (t == (x + z)) (one (x , y)))) (h y)

------------------------------------------------------------------------
-- 2. Which pairs the loops have

private
  only-one : {A B : Set} → (A → B) → (B → A) → ((p q : A) → p ≡ q) → ((p q : B) → p ≡ q) → A ≅ B
  only-one f g a b = iso f g (λ _ → a _ _) (λ _ → b _ _)

  same-number : {m n : Nat} (p q : m ≡ n) → p ≡ q
  same-number = unique _≟_

  same-truth : {a b : Bool} (p q : a ≡ b) → p ≡ q
  same-truth = unique λ { true true → yes refl ; true false → no λ () ; false true → no λ () ; false false → yes refl }

  when≅ : {A : Set} {v : A} (b : Bool) (xs : List A) → (v ∈ when b xs) ≅ (b ≡ true) × (v ∈ xs)
  when≅ true  xs = iso (refl ,_) snd (λ _ → refl) (λ { (e , m) → cong (_, m) (same-truth refl e) })
  when≅ false xs = iso (λ ()) (λ { (() , _) }) (λ ()) (λ { (() , _) })

  equal≅ : (t k : Nat) → ((t == k) ≡ true) ≅ (k ≡ t)
  equal≅ t k = only-one (there t k) (back t k) same-truth same-number
    where
    there : (t k : Nat) → (t == k) ≡ true → k ≡ t
    there zero    zero    e = refl
    there (suc t) (suc k) e = cong suc (there t k e)
    back : (t k : Nat) → k ≡ t → (t == k) ≡ true
    back zero    .zero    refl = refl
    back (suc t) .(suc t) refl = back t t refl

  fits≅ : (q f : Nat) → ((q fits f) ≡ true) ≅ (q ≤ f)
  fits≅ q f = only-one (there q f) (back q f) same-truth (≤-prop q f)
    where
    there : (q f : Nat) → (q fits f) ≡ true → q ≤ f
    there zero    f       e = tt
    there (suc q) (suc f) e = there q f e
    back : (q f : Nat) → q ≤ f → (q fits f) ≡ true
    back zero    f       p = refl
    back (suc q) (suc f) p = back q f p

  downwards≅ : (m x : Nat) → x ∈ downwards m ≅ x ≤ m
  downwards≅ m x = subst (λ xs → x ∈ xs ≅ x ≤ m) (sym (same m)) (down≅ m x)
    where
    same : (m : Nat) → downwards m ≡ down m
    same zero    = refl
    same (suc m) = cong (suc m ∷_) (same m)

  -- An equation of pairs is two equations.
  pair≡ : {a b c d : Nat} → a ≡ c → b ≡ d → (a , b) ≡ (c , d)
  pair≡ refl refl = refl

  fields : {a b c d : Nat} → ((a , b) ∈ one (c , d)) ≅ (c ≡ a) × (d ≡ b)
  fields = ∈-one ∘≅ iso (λ e → cong fst e , cong snd e) (λ { (e , f) → pair≡ e f }) back forth
    where
    back : {x y : Nat × Nat} (e : x ≡ y) → pair≡ (cong fst e) (cong snd e) ≡ e
    back refl = refl
    forth : {a b c d : Nat} (p : (a ≡ c) × (b ≡ d)) → (cong fst (pair≡ (fst p) (snd p)) , cong snd (pair≡ (fst p) (snd p))) ≡ p
    forth (refl , refl) = refl

-- What the problem is for
Fills : (t b c x y : Nat) → Set
Fills t b c x y = (x ≤ b) × (y ≤ c) × ((x + 4 * y) ≡ t)

-- When a call finds a pair: its two draws ask that many questions.
In-time : (b c fuel x y : Nat) → Set
In-time b c fuel x y = (questions b x + questions c y) ≤ fuel

limited≅ : (t b c fuel x y : Nat) → (x , y) ∈ filled-in (4 *_) t b c fuel ≅ Fills t b c x y × In-time b c fuel x y
limited≅ t b c fuel x y =
  ∈-each (downwards b) _ ∘≅ Σ≅ (λ x′ → ×≅ (downwards≅ b x′)
    (∈-each (downwards c) _ ∘≅ Σ≅ λ y′ → ×≅ (downwards≅ c y′)
      (when≅ ((questions b x′ + questions c y′) fits fuel) _ ∘≅ ×≅ (fits≅ (questions b x′ + questions c y′) fuel)
        (when≅ (t == (x′ + 4 * y′)) _ ∘≅ ×≅ (equal≅ t (x′ + 4 * y′)) fields)))) ∘≅ iso
  (λ { (_ , p , _ , q , i , e , refl , refl) → (p , q , e) , i }) (λ { ((p , q , e) , i) → x , p , y , q , i , e , refl , refl })
  (λ { (_ , _ , _ , _ , _ , _ , refl , refl) → refl }) (λ _ → refl)

------------------------------------------------------------------------
-- 3. The guide's search, after any decisions that aren't about the two draws

module _ (t b c fuel : Nat) (δ : Decisions) (ox : Open for-x δ) (oy : Open for-y δ) where

  private
    put-together : {o o′ : Outcome (Nat × Nat)} {xs : List (Nat × Nat)} {s : Status} → o ≡ o′ → answers o′ ≡ xs → status o′ ≡ s → o ≡ outcome xs s
    put-together refl refl refl = refl

    limited : (p : Nat → Nat) {q : Nat → Nat} {o : Outcome (Nat × Nat)} → ((y : Nat) → p y ≡ q y) → o ≡ closed-form p t b c fuel
            → o ≡ outcome (filled-in q t b c fuel) (verdict ((b + c) fits fuel))
    limited p h e = put-together e (trans (loops-answers p t b c fuel) (same-limited h t b c fuel)) (loops-status p t b c fuel)

  -- The guide's three problems: three units for a long piece, and one or two of connector
  fit-search : search fuel δ (guide fitᴸ t b c) ≡ outcome (filled-in (3 *_) t b c fuel) (verdict ((b + c) fits fuel))
  fit-search = limited fit-price fit-times (fit-closed t b c fuel δ ox oy)

  joined-search : search fuel δ (guide joinedᴸ t b c) ≡ outcome (filled-in (4 *_) t b c fuel) (verdict ((b + c) fits fuel))
  joined-search = limited joined-price joined-times (joined-closed t b c fuel δ ox oy)

  heavy-search : search fuel δ (guide heavyᴸ t b c) ≡ outcome (filled-in (5 *_) t b c fuel) (verdict ((b + c) fits fuel))
  heavy-search = limited heavy-price heavy-times (heavy-closed t b c fuel δ ox oy)

------------------------------------------------------------------------
-- 4. With enough fuel every pair is in time.

private
  few : (m v : Nat) → questions m v ≤ m
  few m zero    = ≤-refl m
  few m (suc v) = less m v
    where
    less : (m v : Nat) → m - v ≤ m
    less m       zero    = ≤-refl m
    less zero    (suc v) = tt
    less (suc m) (suc v) = ≤-suc (m - v) m (less m v)

  fitting : (q q′ b c f : Nat) → q ≤ b → q′ ≤ c → (b + c) ≤ f → ((q + q′) fits f) ≡ true
  fitting zero    q′ zero    c f       p p′ e = from (fits≅ q′ f) (through q′ c f p′ e)
    where
    through : (k m n : Nat) → k ≤ m → m ≤ n → k ≤ n
    through zero    m       n       p q = tt
    through (suc k) (suc m) (suc n) p q = through k m n p q
  fitting zero    q′ (suc b) c (suc f) p p′ e = more q′ f (fitting zero q′ b c f tt p′ e)
    where
    more : (q f : Nat) → (q fits f) ≡ true → (q fits suc f) ≡ true
    more zero    f       e = refl
    more (suc q) (suc f) e = more q f e
  fitting (suc q) q′ (suc b) c (suc f) p p′ e = fitting q q′ b c f p p′ e

all-in-time : (p : Nat → Nat) (t b c fuel : Nat) → (b + c) ≤ fuel → filled-in p t b c fuel ≡ filled p t b c
all-in-time p t b c fuel e = each≡ (downwards b) λ x → each≡ (downwards c) λ y →
  cong (λ q → when q (when (t == (x + p y)) (one (x , y)))) (fitting (questions b x) (questions c y) b c fuel (few b x) (few c y) e)

------------------------------------------------------------------------
-- 5. The certified call of CA31A, for every budget k of the solver

module _ (k t b c fuel : Nat) where

  every-fuel : ask-joined k t b c fuel ≡ outcome (filled-in (4 *_) t b c fuel) (verdict ((b + c) fits fuel))
  every-fuel = trans (joined-same k t b c fuel) (joined-search t b c fuel [] (λ _ _ → refl) (λ _ _ → refl))

  -- After other decisions the call returns the same.
  every-fuel-after : (δ : Decisions) → Open for-x δ → Open for-y δ → joined-after k t b c fuel δ ≡ outcome (filled-in (4 *_) t b c fuel) (verdict ((b + c) fits fuel))
  every-fuel-after δ ox oy = trans (joined-after-same k t b c fuel δ) (joined-search t b c fuel δ ox oy)

  -- The changed predictions: without connector, and with two units of it
  without-connector : ask-fit k t b c fuel ≡ outcome (filled-in (3 *_) t b c fuel) (verdict ((b + c) fits fuel))
  without-connector = trans (fit-same k t b c fuel) (fit-search t b c fuel [] (λ _ _ → refl) (λ _ _ → refl))

  two-units : ask-heavy k t b c fuel ≡ outcome (filled-in (5 *_) t b c fuel) (verdict ((b + c) fits fuel))
  two-units = trans (heavy-same k t b c fuel) (heavy-search t b c fuel [] (λ _ _ → refl) (λ _ _ → refl))

  -- b + c is enough, and the list is that of the nested loops.
  finished : (b + c) ≤ fuel → ask-joined k t b c fuel ≡ outcome (filled (4 *_) t b c) exhausted
  finished e = trans every-fuel (trans (cong (λ xs → outcome xs (verdict ((b + c) fits fuel))) (all-in-time (4 *_) t b c fuel e))
    (cong (λ q → outcome (filled (4 *_) t b c) (verdict q)) (from (fits≅ (b + c) fuel) e)))

  -- And b + c is needed, whatever t is.
  needs-all : Exhausted (status (ask-joined k t b c fuel)) → (b + c) ≤ fuel
  needs-all e = to (fits≅ (b + c) fuel) (yes-then ((b + c) fits fuel) (subst (λ o → Exhausted (status o)) every-fuel e))
    where
    yes-then : (q : Bool) → Exhausted (verdict q) → q ≡ true
    yes-then true e = refl

  -- Which pairs a call returns, cut or not. Both sides have one proof at most, so no pair comes twice.
  returned≅ : (x y : Nat) → (x , y) ∈ answers (ask-joined k t b c fuel) ≅ Fills t b c x y × In-time b c fuel x y
  returned≅ x y = subst (λ o → (x , y) ∈ answers o ≅ Fills t b c x y × In-time b c fuel x y) (sym every-fuel) (limited≅ t b c fuel x y)

  at-most-once : (x y : Nat) (p q : (x , y) ∈ answers (ask-joined k t b c fuel)) → p ≡ q
  at-most-once x y p q = trans (sym (from-to i p)) (trans (cong (from i) (one-proof (to i p) (to i q))) (from-to i q))
    where
    i = returned≅ x y
    one-proof : (p q : Fills t b c x y × In-time b c fuel x y) → p ≡ q
    one-proof ((p , q , e) , i) ((p′ , q′ , e′) , i′) with ≤-prop x b p p′ | ≤-prop y c q q′ | same-number e e′ | ≤-prop (questions b x + questions c y) fuel i i′
    ... | refl | refl | refl | refl = refl

  -- What a cut call returns is right, and what it leaves out was too late.
  fills : (x y : Nat) → (x , y) ∈ answers (ask-joined k t b c fuel) → Fills t b c x y
  fills x y m = fst (to (returned≅ x y) m)

  too-late : (x y : Nat) → Fills t b c x y → ((x , y) ∈ answers (ask-joined k t b c fuel) → ⊥) → In-time b c fuel x y → ⊥
  too-late x y p n i = n (from (returned≅ x y) (p , i))

------------------------------------------------------------------------
-- 6. CA31A's loops, which add up what the long pieces take

private
  outside : (k y z : Nat) → y + (k + z) ≡ k + (y + z)
  outside k zero    z = refl
  outside k (suc y) z = trans (cong suc (outside k y z)) (sym (after k (y + z)))
    where
    after : (k m : Nat) → k + suc m ≡ suc (k + m)
    after zero    m = refl
    after (suc k) m = cong suc (after k m)

  one-more : (y : Nat) → 4 * suc y ≡ (4 + 4 * y)
  one-more y = trans (cong (λ z → suc (y + suc (y + suc z))) (outside 1 y (1 * y)))
    (trans (cong (λ z → suc (y + suc z)) (outside 2 y (2 * y))) (cong suc (outside 3 y (3 * y))))

  adding-up : (f : Nat → Nat) → f zero ≡ 0 → ((y : Nat) → f (suc y) ≡ (4 + f y)) → (y : Nat) → 4 * y ≡ f y
  adding-up f z s zero    = sym z
  adding-up f z s (suc y) = trans (one-more y) (trans (cong (4 +_) (adding-up f z s y)) (sym (s y)))

as-in-CA31A : (t b c : Nat) → outcome (filled (4 *_) t b c) exhausted ≡ loops 4 t b c
as-in-CA31A t b c = cong (λ xs → outcome xs exhausted) (same-loops (adding-up _ refl λ _ → refl) t b c)

-- CA31A compared small bounds, and here are all of them.
certified-loops : (k t b c fuel : Nat) → (b + c) ≤ fuel → ask-joined k t b c fuel ≡ loops 4 t b c
certified-loops k t b c fuel e = trans (finished k t b c fuel e) (as-in-CA31A t b c)
