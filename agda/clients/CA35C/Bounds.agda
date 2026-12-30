{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35C: questions about VALUES in the chain, "in a branch where the draw goes up to m, is it v?".
-- A value has one depth only if the bound is known. So such a question is taken only if the answers
-- themselves settle that bound. A bound of another branch is refused.
module CA35C.Bounds where

open import Agda.Builtin.Nat using (_-_)
open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import CA31A.Stock using (Answer)
open import CA10F.Closed using (single)
open import CA11H.Closed using (only-if)
open import CA33B.Draws using (Draw; fixed; ask; walk-rest)
open import CA33Q.Names using (as-bool; left-of)
open import CA35C.Chain
open import CA35C.Asked

------------------------------------------------------------------------
-- 1. Requests and their meaning. The meaning reads the values, and doesn't look at bounds or depths.

record Asked : Set where
  constructor in-range
  field
    draw   : Which
    bound  : Nat          -- the bound that the question has in mind
    value  : Nat
    answer : Answer

Request : Set
Request = List Asked

value-of : Request → Which → Nat → Maybe Bool
value-of []                      w v = nothing
value-of (in-range w′ m′ v′ a ∷ r) w v = if-both (same-draw w w′) (v ≟ v′) (just (as-bool a)) (value-of r w v)

as-meant : Request → (b t fuel : Nat) → Outcome (Nat × Nat)
as-meant r b t fuel = loops t (left-of (value-of r first) b) (left-of (value-of r second)) (left-of (value-of r third)) fuel

------------------------------------------------------------------------
-- 2. The same by depth, and the bound that the answers settle

by-depth : Request → Answers
by-depth []                      = []
by-depth (in-range w m v a ∷ r) = ((w , m - v) , a) ∷ by-depth r

only : Draw → Maybe Nat
only (fixed v) = just v
only (ask _ _) = nothing

after-one : Maybe Nat → (Nat → Draw) → Maybe Nat
after-one nothing  d = nothing
after-one (just u) d = only (d u)

-- The one bound of a draw in all branches that are left, if there is one
settled-bound : Answers → Nat → Which → Maybe Nat
settled-bound l b first  = just b
settled-bound l b second = only (left-by l first b)
settled-bound l b third  = after-one (settled-bound l b second) (left-by l second)

------------------------------------------------------------------------
-- 3. The check

Fits : Answers → Nat → Asked → Set
Fits l b (in-range w m v a) = (settled-bound l b w ≡ just m) × (1 ≤ v) × (v ≤ m)

All-fit : Answers → Nat → Request → Set
All-fit l b []      = ⊤
All-fit l b (q ∷ r) = Fits l b q × All-fit l b r

private
  same-bound : (m m′ : Maybe Nat) → Dec (m ≡ m′)
  same-bound nothing  nothing  = yes refl
  same-bound nothing  (just _) = no λ ()
  same-bound (just _) nothing  = no λ ()
  same-bound (just m) (just n) with m ≟ n
  ... | yes e = yes (cong just e)
  ... | no d  = no λ e → d (cong (λ { (just k) → k ; nothing → m }) e)

  at-most? : (m n : Nat) → Dec (m ≤ n)
  at-most? zero    n       = yes tt
  at-most? (suc m) zero    = no λ ()
  at-most? (suc m) (suc n) = at-most? m n

  and? : {P Q : Set} → Dec P → Dec Q → Dec (P × Q)
  and? (yes p) (yes q) = yes (p , q)
  and? (yes _) (no n)  = no λ p → n (snd p)
  and? (no n)  _       = no λ p → n (fst p)

all-fit? : (l : Answers) (b : Nat) (r : Request) → Dec (All-fit l b r)
all-fit? l b []                     = yes tt
all-fit? l b (in-range w m v a ∷ r) = and? (and? (same-bound (settled-bound l b w) (just m)) (and? (at-most? 1 v) (at-most? v m))) (all-fit? l b r)

if-fit : {P A : Set} → Dec P → A → Maybe A
if-fit (yes _) a = just a
if-fit (no _)  a = nothing

-- An outcome only if every question fits. The names come from the described draws.
answered : (s : Supply) (r : Request) (b t fuel : Nat) → Maybe (Outcome (Nat × Nat))
answered s r b t fuel = if-fit (all-fit? (by-depth r) b r) (search fuel (names s b t (by-depth r)) (tree-at s b t))

------------------------------------------------------------------------
-- 4. What fits means what it says.

private
  ≤-self : (n : Nat) → n ≤ n
  ≤-self zero    = tt
  ≤-self (suc n) = ≤-self n

  up : (a n : Nat) → a ≤ n → a ≤ suc n
  up zero    n       h = tt
  up (suc a) zero    h = ⊥-elim h
  up (suc a) (suc n) h = up a n h

  less : (n k : Nat) → (n - k) ≤ n
  less n       zero    = ≤-self n
  less zero    (suc k) = tt
  less (suc n) (suc k) = up (n - k) n (less n k)

  one-more : (n a : Nat) → a ≤ n → (suc n - a) ≡ suc (n - a)
  one-more n       zero    h = refl
  one-more zero    (suc a) h = ⊥-elim h
  one-more (suc n) (suc a) h = one-more n a h

  back : (n k : Nat) → k ≤ n → (n - (n - k)) ≡ k
  back n       zero    p = less-self n
    where
    less-self : (n : Nat) → (n - n) ≡ 0
    less-self zero    = refl
    less-self (suc n) = less-self n
  back zero    (suc k) p = ⊥-elim p
  back (suc n) (suc k) p = trans (one-more n (n - k) (less n k)) (cong suc (back n k p))

  one-depth : (m v v′ : Nat) → v ≤ m → v′ ≤ m → (m - v) ≡ (m - v′) → v ≡ v′
  one-depth m v v′ h h′ e = trans (sym (back m v h)) (trans (cong (m -_) e) (back m v′ h′))

  is-just : {A : Set} {a b : A} → just a ≡ just b → a ≡ b
  is-just {a = a} e = cong (λ { (just x) → x ; nothing → a }) e

  left≡ : (a a′ : Nat → Maybe Bool) (m : Nat) → ((v : Nat) → v ≤ m → a v ≡ a′ v) → left-of a m ≡ left-of a′ m
  left≡ a a′ zero    h = refl
  left≡ a a′ (suc m) h with a (suc m) | a′ (suc m) | h (suc m) (≤-self m)
  ... | just false | _ | refl = refl
  ... | just true  | _ | refl = left≡ a a′ m λ v v≤ → h v (up v m v≤)
  ... | nothing    | _ | refl = cong (ask (suc m)) (left≡ a a′ m λ v v≤ → h v (up v m v≤))

  -- Where a draw goes up to m, the depth m - v is the value v.
  same-answer : (l : Answers) (b : Nat) (r : Request) → All-fit l b r → (w : Which) (m v : Nat) → ((n : Nat) → settled-bound l b w ≡ just n → m ≡ n) → v ≤ m
              → answer-to (by-depth r) w (m - v) ≡ value-of r w v
  same-answer l b []                        fits                 w m v h v≤ = refl
  same-answer l b (in-range w′ m′ v′ a ∷ r) ((e , _ , v′≤) , fits) w m v h v≤ with same-draw w w′
  ... | no _  = same-answer l b r fits w m v h v≤
  ... | yes d = by (v ≟ v′) ((m - v) ≟ (m′ - v′))
    where
    m-is : m ≡ m′
    m-is = h m′ (trans (cong (settled-bound l b) d) e)
    by : (p : Dec (v ≡ v′)) (q : Dec ((m - v) ≡ (m′ - v′))) → if-both (yes d) q (just (as-bool a)) (answer-to (by-depth r) w (m - v)) ≡ if-both (yes d) p (just (as-bool a)) (value-of r w v)
    by (yes _) (yes _) = refl
    by (no _)  (no _)  = same-answer l b r fits w m v h v≤
    by (yes p) (no n)  = ⊥-elim (n (cong₂ _-_ m-is p))
      where
      cong₂ : (f : Nat → Nat → Nat) {a a′ c c′ : Nat} → a ≡ a′ → c ≡ c′ → f a c ≡ f a′ c′
      cong₂ f refl refl = refl
    by (no n)  (yes q) = ⊥-elim (n (one-depth m v v′ v≤ (subst (v′ ≤_) (sym m-is) v′≤) (trans q (cong (_- v′) (sym m-is)))))

  only-one : (d : Draw) → Offers (λ v → (n : Nat) → only d ≡ just n → v ≡ n) d
  only-one (fixed v) = λ n → is-just
  only-one (ask v d) = (λ n ()) , always (λ v n ()) d

meaning : (r : Request) (b t fuel : Nat) → All-fit (by-depth r) b r → expected (by-depth r) b t fuel ≡ as-meant r b t fuel
meaning r b t fuel fits =
  trans (walk-offered (Bounded second) fuel (left-by l first b) _ _ (only-one (left-by l first b)) λ x f hx →
    trans (cong (λ d → walk-rest f d (to-z (left-by l third) x)) (same second x hx))
    (walk-offered (Bounded third) f (left-of (value-of r second) x) (to-z (left-by l third) x) (to-z (left-of (value-of r third)) x) (subst (Offers (Bounded third)) (same second x hx) (third-bound x hx)) λ y g hy →
      cong (λ d → walk-rest g d (at-end x y)) (same third y hy)))
  (cong (λ d → walk-rest fuel d λ x f → walk-rest f (left-of (value-of r second) x) (to-z (left-of (value-of r third)) x)) (same first b λ n → is-just))
  where
  at-end : (x y z g : Nat) → Outcome (Nat × Nat)
  at-end x y z _ = only-if t ((x + y) + z) (single (x , y))
  to-z : (Nat → Draw) → (x y g : Nat) → Outcome (Nat × Nat)
  to-z d x y g = walk-rest g (d y) (at-end x y)
  l = by-depth r
  Bounded : Which → Nat → Set
  Bounded w m = (n : Nat) → settled-bound l b w ≡ just n → m ≡ n
  same : (w : Which) (m : Nat) → Bounded w m → left-by l w m ≡ left-of (value-of r w) m
  same w m h = left≡ _ _ m λ v v≤ → same-answer l b r fits w m v h v≤
  third-bound : (x : Nat) → Bounded second x → Offers (Bounded third) (left-by l second x)
  third-bound x hx = by (settled-bound l b second) refl
    where
    by : (m : Maybe Nat) → settled-bound l b second ≡ m → Offers (Bounded third) (left-by l second x)
    by nothing  e = always {P = Bounded third} (λ y n q → ⊥-elim (none (trans (cong (λ m → after-one m (left-by l second)) (sym e)) q))) (left-by l second x)
      where
      none : {n : Nat} → nothing ≡ just n → ⊥
      none ()
    by (just u) e = weaker (left-by l second x) (only-one (left-by l second x))
      where
      -- The one bound of z is what is left of y at x, which is u.
      as-at-x : (n : Nat) → settled-bound l b third ≡ just n → only (left-by l second x) ≡ just n
      as-at-x n q = trans (cong (λ x → only (left-by l second x)) (hx u e)) (trans (cong (λ m → after-one m (left-by l second)) (sym e)) q)
      weaker : (d : Draw) → Offers (λ y → (n : Nat) → only (left-by l second x) ≡ just n → y ≡ n) d → Offers (Bounded third) d
      weaker (fixed v) p       = λ n q → p n (as-at-x n q)
      weaker (ask v d) (p , q) = (λ n k → p n (as-at-x n k)) , weaker d q

-- At every supply and fuel, an outcome is what the values say.
answered-right : (s : Supply) (r : Request) (b t fuel : Nat) → (answered s r b t fuel ≡ just (as-meant r b t fuel)) ⊎ ((answered s r b t fuel ≡ nothing) × (All-fit (by-depth r) b r → ⊥))
answered-right s r b t fuel with all-fit? (by-depth r) b r
... | yes fits = inl (cong just (trans (derived (by-depth r) b t fuel s) (meaning r b t fuel fits)))
... | no n     = inr (refl , n)
