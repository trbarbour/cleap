{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35B: a small language of statements about the draws x and y of CA19F's `bundle`, and what
-- can be done with a request in it. Its meaning, `meant`, is a condition on x and y and knows no
-- name. A plan has proof that it does what is meant. A request is refused only with proof that no
-- answers to the search's questions say it.
--
-- Nothing is guessed from the form of a statement. The answers are proposed from the meaning
-- (`Depths.propose`) and then compared with it for all x up to b and y up to x.
module CA35B.Language where

open import Agda.Builtin.Nat using (_-_; _==_)
open import Kics.Base
open import Kics.Bag
open import Kics.Runtime using (_≤_)
open import CA31A.Stock using (Answer) renaming (yes to says-yes; no to says-no)
open import CA34A.Asked using (Question; x-is; y-below-x; z-is; answer-to) renaming (Said to Answers)
open import CA35B.Depths

------------------------------------------------------------------------
-- 1. The language

data Statement : Set where
  x-equals x-differs : Nat → Statement            -- x is u, x isn't u
  y-equals y-differs : Nat → Statement            -- absolute: y is v, y isn't v
  y-less y-not-less  : Nat → Statement            -- relative: y is x less k (and 0 if k is more), it isn't, unless y is 0
  not-both           : (u v : Nat) → Statement    -- one branch: if x is u, then y isn't v

Request : Set
Request = List Statement

holds : Statement → Nat → Nat → Bool
holds (x-equals u)   x y = x == u
holds (x-differs u)  x y = not (x == u)
holds (y-equals v)   x y = y == v
holds (y-differs v)  x y = not (y == v)
holds (y-less k)     x y = y == (x - k)
holds (y-not-less k) x y = (y == 0) || not (x == (y + k))
holds (not-both u v) x y = not ((x == u) && (y == v))

meant : Request → Nat → Nat → Bool
meant []      x y = true
meant (a ∷ r) x y = holds a x y && meant r x y

------------------------------------------------------------------------
-- 2. Answers that say a condition exactly

Condition : Set
Condition = Nat → Nat → Bool

-- f answers the questions about x, from "is it b?" on, and d those about y, from "is it x?" on.
Fits : Condition → Nat → (f d : Nat → Maybe Bool) → Set
Fits H b f d = (x y : Nat) → x ≤ b → y ≤ x → (keeps f b (b - x) && keeps d x (x - y)) ≡ H x y

No-names : Condition → Nat → Set
No-names H b = (f d : Nat → Maybe Bool) → Fits H b f d → ⊥

about-x : Answers → Nat → Nat → Maybe Bool
about-x l b k = answer-to l (x-is (b - k))

about-y : Answers → Nat → Maybe Bool
about-y l k = answer-to l (y-below-x k)

record Named (H : Condition) (b : Nat) : Set where
  constructor named
  field
    list  : Answers
    exact : Fits H b (about-x list b) (about-y list)
    quiet : (v : Nat) → answer-to list (z-is v) ≡ nothing
open Named public

------------------------------------------------------------------------
-- 3. The proposal

≤-self : (n : Nat) → n ≤ n
≤-self zero    = tt
≤-self (suc n) = ≤-self n

≤-up : (a n : Nat) → a ≤ n → a ≤ suc n
≤-up zero    n       h = tt
≤-up (suc a) (suc n) h = ≤-up a n h

less : (n k : Nat) → (n - k) ≤ n
less n       zero    = ≤-self n
less zero    (suc k) = tt
less (suc n) (suc k) = ≤-up (n - k) n (less n k)

back : (n k : Nat) → k ≤ n → (n - (n - k)) ≡ k
back n       zero    p = less-self n
  where
  less-self : (n : Nat) → (n - n) ≡ 0
  less-self zero    = refl
  less-self (suc n) = less-self n
back (suc n) (suc k) p = trans (lift n (n - k) (less n k)) (cong suc (back n k p))
  where
  lift : (n a : Nat) → a ≤ n → (suc n - a) ≡ suc (n - a)
  lift n       zero    h = refl
  lift (suc n) (suc a) h = lift n a h

private
  possible : Condition → Nat → Bool
  possible H x = not (every x λ y → not (H x y))

  best-x best-y : Condition → Nat → Nat → Maybe Bool
  best-x H b = propose b (_== b) λ _ k → possible H (b - k)
  best-y H b = propose b (possible H) λ x k → H x (x - k)

  same-number : (n : Nat) → (n == n) ≡ true
  same-number zero    = refl
  same-number (suc n) = same-number n

  equal : (m n : Nat) → (m == n) ≡ true → m ≡ n
  equal zero    zero    e = refl
  equal (suc m) (suc n) e = cong suc (equal m n e)

  -- What is possible has a y, and what isn't has none.
  has-one : (H : Condition) (x y : Nat) → y ≤ x → H x y ≡ true → possible H x ≡ true
  has-one H x y y≤ h = by (every x λ y → not (H x y)) refl
    where
    by : (b : Bool) → (every x λ y → not (H x y)) ≡ b → not b ≡ true
    by false e = refl
    by true  e = never h (not-true _ (every-is x _ e y y≤))

  has-none : (H : Condition) (x : Nat) → possible H x ≡ false → (y : Nat) → y ≤ x → H x y ≡ false
  has-none H x e y y≤ = by (H x y) refl
    where
    by : (b : Bool) → H x y ≡ b → b ≡ false
    by false _ = refl
    by true  h = never (has-one H x y y≤ h) e

module _ (H : Condition) (b : Nat) where

  -- If any answers fit, so do the proposed ones.
  best : (f d : Nat → Maybe Bool) → Fits H b f d → Fits H b (best-x H b) (best-y H b)
  best f d fit x y x≤ y≤ = by (possible H x) refl
    where
    at-x : (x : Nat) → x ≤ b → keeps f b (b - x) ≡ possible H x
    at-x x x≤ = or (keeps f b (b - x)) refl
      where
      or : (a : Bool) → keeps f b (b - x) ≡ a → a ≡ possible H x
      or true  e = let k , k≤ , g = gives d x in sym (has-one H x (x - k) (less x k)
        (trans (sym (fit x (x - k) x≤ (less x k))) (both-true e (trans (cong (keeps d x) (back x k k≤)) g))))
      or false e = sym (none (possible H x) refl)
        where
        none : (p : Bool) → possible H x ≡ p → p ≡ false
        none false _ = refl
        none true  p = never p (cong not (is-every x _ λ y y≤ → is-false (trans (sym (fit x y x≤ y≤)) (cong (_&& keeps d x (x - y)) e))))

    in-x : keeps (best-x H b) b (b - x) ≡ possible H x
    in-x = trans (proposed b (_== b) (λ _ k → possible H (b - k)) f
        (λ x′ _ e k k≤ → subst (λ n → (k ≤ n) → keeps f n k ≡ possible H (b - k)) (sym (equal x′ b e))
          (λ k≤ → trans (cong (keeps f b) (sym (back b k k≤))) (at-x (b - k) (less b k))) k≤)
        b (≤-self b) (same-number b) (b - x) (less b x))
      (cong (possible H) (back b x x≤))

    in-y : possible H x ≡ true → keeps (best-y H b) x (x - y) ≡ H x y
    in-y e = trans (proposed b (possible H) (λ x k → H x (x - k)) d
        (λ x x≤ e k k≤ → trans (trans (cong (keeps d x) (sym (back x k k≤))) (cong (_&& keeps d x (x - (x - k))) (sym (trans (at-x x x≤) e)))) (fit x (x - k) x≤ (less x k)))
        x x≤ e (x - y) (less x y))
      (cong (H x) (back x y y≤))

    by : (p : Bool) → possible H x ≡ p → (keeps (best-x H b) b (b - x) && keeps (best-y H b) x (x - y)) ≡ H x y
    by true  e = trans (cong (_&& keeps (best-y H b) x (x - y)) (trans in-x e)) (in-y e)
    by false e = trans (cong (_&& keeps (best-y H b) x (x - y)) (trans in-x e)) (sym (has-none H x e y y≤))

------------------------------------------------------------------------
-- 4. The proposal as a list of answers

private
  answer : Bool → Answer
  answer false = says-yes
  answer true  = says-no

  with-answer : Question → Maybe Bool → Answers → Answers
  with-answer q nothing  l = l
  with-answer q (just a) l = (q , answer a) ∷ l

  -- Answers to the questions number 0 .. n - 1
  say : (Nat → Question) → (Nat → Maybe Bool) → Nat → Answers → Answers
  say q f zero    l = l
  say q f (suc n) l = with-answer (q n) (f n) (say q f n l)

  hit : (q : Question) (a : Bool) (l : Answers) → answer-to ((q , answer a) ∷ l) q ≡ just a
  hit (x-is v) a l with v ≟ v
  hit (x-is v) false l | yes _ = refl
  hit (x-is v) true  l | yes _ = refl
  ... | no n  = ⊥-elim (n refl)
  hit (y-below-x v) a l with v ≟ v
  hit (y-below-x v) false l | yes _ = refl
  hit (y-below-x v) true  l | yes _ = refl
  ... | no n  = ⊥-elim (n refl)
  hit (z-is v) a l with v ≟ v
  hit (z-is v) false l | yes _ = refl
  hit (z-is v) true  l | yes _ = refl
  ... | no n  = ⊥-elim (n refl)

  miss : (p q : Question) (a : Answer) (l : Answers) → (q ≡ p → ⊥) → answer-to ((p , a) ∷ l) q ≡ answer-to l q
  miss (x-is v) (x-is w) a l n with w ≟ v
  ... | yes e = ⊥-elim (n (cong x-is e))
  ... | no _  = refl
  miss (y-below-x v) (y-below-x w) a l n with w ≟ v
  ... | yes e = ⊥-elim (n (cong y-below-x e))
  ... | no _  = refl
  miss (z-is v) (z-is w) a l n with w ≟ v
  ... | yes e = ⊥-elim (n (cong z-is e))
  ... | no _  = refl
  miss (x-is _) (y-below-x _) a l n = refl
  miss (x-is _) (z-is _)      a l n = refl
  miss (y-below-x _) (x-is _) a l n = refl
  miss (y-below-x _) (z-is _) a l n = refl
  miss (z-is _) (x-is _)      a l n = refl
  miss (z-is _) (y-below-x _) a l n = refl

  other : (p q : Question) (m : Maybe Bool) (l : Answers) → (q ≡ p → ⊥) → answer-to (with-answer p m l) q ≡ answer-to l q
  other p q nothing  l n = refl
  other p q (just a) l n = miss p q (answer a) l n

  not-asked : (q : Nat → Question) (f : Nat → Maybe Bool) (n : Nat) (l : Answers) (p : Question) → ((k : Nat) → suc k ≤ n → p ≡ q k → ⊥) → answer-to (say q f n l) p ≡ answer-to l p
  not-asked q f zero    l p h = refl
  not-asked q f (suc n) l p h = trans (other (q n) p (f n) _ (h n (≤-self n))) (not-asked q f n l p λ k k< → h k (≤-up (suc k) n k<))

  asked : (q : Nat → Question) (f : Nat → Maybe Bool) (n : Nat) (l : Answers)
        → ((i j : Nat) → suc i ≤ n → suc j ≤ n → q i ≡ q j → i ≡ j) → ((k : Nat) → suc k ≤ n → answer-to l (q k) ≡ nothing)
        → (k : Nat) → suc k ≤ n → answer-to (say q f n l) (q k) ≡ f k
  asked q f (suc n) l inj open′ k k< with k ≟ n
  ... | yes refl = here (f k) refl
    where
    here : (m : Maybe Bool) → f k ≡ m → answer-to (with-answer (q k) m (say q f k l)) (q k) ≡ m
    here (just a) e = hit (q k) a (say q f k l)
    here nothing  e = trans (not-asked q f k l (q k) λ j j< e → below j k j< (sym (inj k j k< (≤-up (suc j) k j<) e))) (open′ k k<)
      where
      below : (j k : Nat) → suc j ≤ k → j ≡ k → ⊥
      below j k h e = under k (subst (λ i → suc i ≤ k) e h)
        where
        under : (k : Nat) → suc k ≤ k → ⊥
        under zero    h = ⊥-elim h
        under (suc k) h = under k h
  ... | no k≢ = trans (other (q n) (q k) (f n) _ λ e → k≢ (inj k n k< (≤-self n) e)) (asked q f n l (λ i j i< j< → inj i j (≤-up (suc i) n i<) (≤-up (suc j) n j<)) (λ i i< → open′ i (≤-up (suc i) n i<)) k (smaller k n k< k≢))
    where
    smaller : (k n : Nat) → k ≤ n → (k ≡ n → ⊥) → suc k ≤ n
    smaller zero    zero    h n = ⊥-elim (n refl)
    smaller zero    (suc n) h _ = tt
    smaller (suc k) (suc n) h e = smaller k n h λ p → e (cong suc p)

module _ (H : Condition) (b : Nat) where

  best-list : Answers
  best-list = say (λ k → x-is (b - k)) (best-x H b) b (say y-below-x (best-y H b) b [])

  private
    number-x number-y : Question → Nat
    number-x (x-is v) = v
    number-x _        = 0
    number-y (y-below-x v) = v
    number-y _             = 0

    is-x is-y : Question → Set
    is-x (x-is _) = ⊤
    is-x _        = ⊥
    is-y (y-below-x _) = ⊤
    is-y _             = ⊥

    of-y : (q : Question) → (is-y q → ⊥) → answer-to (say y-below-x (best-y H b) b []) q ≡ nothing
    of-y q n = not-asked y-below-x (best-y H b) b [] q λ k _ e → n (subst is-y (sym e) tt)

    before : (k n : Nat) → suc k ≤ n → k ≤ n
    before zero    n       h = tt
    before (suc k) (suc n) h = before k n h

  in-list-x : (k : Nat) → suc k ≤ b → about-x best-list b k ≡ best-x H b k
  in-list-x = asked (λ k → x-is (b - k)) (best-x H b) b _
    (λ i j i< j< e → trans (sym (back b i (before i b i<))) (trans (cong (b -_) (cong number-x e)) (back b j (before j b j<))))
    λ k _ → of-y (x-is (b - k)) λ ()

  in-list-y : (k : Nat) → suc k ≤ b → about-y best-list k ≡ best-y H b k
  in-list-y k k< = trans (not-asked (λ k → x-is (b - k)) (best-x H b) b _ (y-below-x k) λ j _ e → subst is-x (sym e) tt)
    (asked y-below-x (best-y H b) b [] (λ i j _ _ → cong number-y) (λ _ _ → refl) k k<)

  in-list-z : (v : Nat) → answer-to best-list (z-is v) ≡ nothing
  in-list-z v = trans (not-asked (λ k → x-is (b - k)) (best-x H b) b _ (z-is v) λ j _ e → subst is-x (sym e) tt) (of-y (z-is v) λ ())

  -- The list says what the proposal says.
  same-as-best : (x y : Nat) → x ≤ b
    → (keeps (about-x best-list b) b (b - x) && keeps (about-y best-list) x (x - y)) ≡ (keeps (best-x H b) b (b - x) && keeps (best-y H b) x (x - y))
  same-as-best x y x≤ = both≡ (keeps-same _ _ b (b - x) in-list-x) (keeps-same _ _ x (x - y) λ j j< → in-list-y j (≤-trans (suc j) x b j< x≤))
    where
    open import CA10F.Exact using (≤-trans)
    both≡ : {a a′ c c′ : Bool} → a ≡ a′ → c ≡ c′ → (a && c) ≡ (a′ && c′)
    both≡ refl refl = refl

------------------------------------------------------------------------
-- 5. Names, or proof that there are none

private
  same? : Bool → Bool → Bool
  same? true  b = b
  same? false b = not b

  is-same : (a b : Bool) → same? a b ≡ true → a ≡ b
  is-same true  b e = sym e
  is-same false b e = sym (not-true b e)

  the-same : {a b : Bool} → a ≡ b → same? a b ≡ true
  the-same {true}  refl = refl
  the-same {false} refl = refl

module _ (H : Condition) (b : Nat) where

  private
    says : Nat → Nat → Bool
    says x y = keeps (about-x (best-list H b) b) b (b - x) && keeps (about-y (best-list H b)) x (x - y)

  tested : Bool
  tested = every b λ x → every x λ y → same? (says x y) (H x y)

  names? : Named H b ⊎ No-names H b
  names? = by tested refl
    where
    by : (a : Bool) → tested ≡ a → Named H b ⊎ No-names H b
    by true  e = inl (named (best-list H b) (λ x y x≤ y≤ → is-same _ _ (every-is x _ (every-is b _ e x x≤) y y≤)) (in-list-z H b))
    by false e = inr λ f d fit → never (is-every b _ λ x x≤ → is-every x _ λ y y≤ →
      the-same (trans (same-as-best H b x y x≤) (best H b f d fit x y x≤ y≤))) e

------------------------------------------------------------------------
-- 6. Plans

-- The first exclusion of a pair, and the other statements
split : Request → Maybe (Nat × Nat × Request)
split []                 = nothing
split (not-both u v ∷ r) = just (u , v , r)
split (a ∷ r)            = more a (split r)
  where
  more : Statement → Maybe (Nat × Nat × Request) → Maybe (Nat × Nat × Request)
  more a nothing            = nothing
  more a (just (u , v , r)) = just (u , v , a ∷ r)

data Plan (r : Request) (b : Nat) : Set where
  by-names : Named (meant r) b → Plan r b
  -- A guard for one branch, only where names can't do it
  by-guard : (u v : Nat) (rest : Request) → Named (meant rest) b → ((x y : Nat) → (meant rest x y && holds (not-both u v) x y) ≡ meant r x y) → No-names (meant r) b → Plan r b
  no-way   : No-names (meant r) b → Plan r b

private
  Splits : Request → Maybe (Nat × Nat × Request) → Set
  Splits r nothing                = ⊤
  Splits r (just (u , v , rest)) = (x y : Nat) → (meant rest x y && holds (not-both u v) x y) ≡ meant r x y

  swapped : (a b : Bool) → (a && b) ≡ (b && a)
  swapped true  true  = refl
  swapped true  false = refl
  swapped false true  = refl
  swapped false false = refl

  and-more : (a b c d : Bool) → (b && c) ≡ d → ((a && b) && c) ≡ (a && d)
  and-more true  b c d e = e
  and-more false b c d e = refl

splits : (r : Request) → Splits r (split r)
splits []                   = tt
splits (not-both u v ∷ r)   = λ x y → swapped (meant r x y) _
splits (x-equals u ∷ r)     with split r | splits r
... | nothing | _ = tt
... | just _  | h = λ x y → and-more (holds (x-equals u) x y) _ _ _ (h x y)
splits (x-differs u ∷ r)    with split r | splits r
... | nothing | _ = tt
... | just _  | h = λ x y → and-more (holds (x-differs u) x y) _ _ _ (h x y)
splits (y-equals u ∷ r)     with split r | splits r
... | nothing | _ = tt
... | just _  | h = λ x y → and-more (holds (y-equals u) x y) _ _ _ (h x y)
splits (y-differs u ∷ r)    with split r | splits r
... | nothing | _ = tt
... | just _  | h = λ x y → and-more (holds (y-differs u) x y) _ _ _ (h x y)
splits (y-less u ∷ r)       with split r | splits r
... | nothing | _ = tt
... | just _  | h = λ x y → and-more (holds (y-less u) x y) _ _ _ (h x y)
splits (y-not-less u ∷ r)   with split r | splits r
... | nothing | _ = tt
... | just _  | h = λ x y → and-more (holds (y-not-less u) x y) _ _ _ (h x y)

plan : (r : Request) (b : Nat) → Plan r b
plan r b = by (names? (meant r) b)
  where
  guarded : No-names (meant r) b → (m : Maybe (Nat × Nat × Request)) → Splits r m → Plan r b
  guarded un nothing                _ = no-way un
  guarded un (just (u , v , rest)) h = on (names? (meant rest) b)
    where
    on : Named (meant rest) b ⊎ No-names (meant rest) b → Plan r b
    on (inl n) = by-guard u v rest n h un
    on (inr _) = no-way un
  by : Named (meant r) b ⊎ No-names (meant r) b → Plan r b
  by (inl n)  = by-names n
  by (inr un) = guarded un (split r) (splits r)
