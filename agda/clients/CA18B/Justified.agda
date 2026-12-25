{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18B, the proof about the hints. `erased`: without its hints the tree is the
-- generated one. `justified`: every success below a hint has the bits. Both hold for
-- every sum, every target and every lifted number, whatever program made the number.
module CA18B.Justified where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run)
open import Kics.Types
open import Kics.Examples using (_+ᴸ_)
open import Link.Read using (Envᴸ; valueᴸ)
open import Meaning.Demand using (Ctx; ∅; _▸_; Var; here; there; nat; _⊗_)
open import Search.Programs using (numᴸ)
open import CA11H.Workload using (lessᴸ; minusᴸ; settledᴸ)
open import CA13H.Language renaming (Var to Unknown)
open import CA15E.Assignments
open import CA15E.Prune hiding (skip)
open import CA15E.Sound using (Each; each-++; row; look-tabulate; all-++; Justified; Closed)
open import CA18B.Numbers
open import CA18B.Syntax
open import CA18B.Hints

private variable
  Γ : Ctx

------------------------------------------------------------------------
-- 1. Without the hints it is the generated tree

private
  choices : {A : Set} {i : ID} {l l′ r r′ : Tree A} → l ≡ l′ → r ≡ r′ → choice i l r ≡ choice i l′ r′
  choices refl refl = refl

  -- The values of the items, as lifted numbers
  value : Envᴸ Γ → Item Γ → Natᴸ
  value γ unit   = sucᴸ zeroᴸ
  value γ (at x) = valueᴸ x γ

  values : Envᴸ Γ → List (Item Γ) → List Natᴸ
  values γ []       = []
  values γ (i ∷ us) = value γ i ∷ values γ us

  values-++ : (γ : Envᴸ Γ) (us js : List (Item Γ)) (as : List Natᴸ) → (values γ (us ++ js) ++ as) ≡ (values γ us ++ (values γ js ++ as))
  values-++ γ []       js as = refl
  values-++ γ (i ∷ us) js as = cong (value γ i ∷_) (values-++ γ us js as)

  no-more : (as : List Natᴸ) → (as ++ []) ≡ as
  no-more []       = refl
  no-more (a ∷ as) = cong (a ∷_) (no-more as)

  module Reading {A : Set} (T : Tree A) where

    done : Left → Tree A
    done (just zero)    = T
    done (just (suc _)) = fail
    done nothing        = fail

    list   : Left → List Natᴸ → Tree A
    number : Left → Natᴸ → List Natᴸ → Tree A
    list o []       = done o
    list o (a ∷ as) = number o a as
    number o zeroᴸ           as = list o as
    number o (sucᴸ a)        as = number (less-one o) a as
    number o (choiceᴺ i l r) as = choice i (number o l as) (number o r as)
    number o failᴺ           as = fail

    -- What follows may be replaced by its like.
    number-alike : (a : Natᴸ) {as bs : List Natᴸ} → ((o : Left) → list o as ≡ list o bs) → (o : Left) → number o a as ≡ number o a bs
    number-alike zeroᴸ           h o = h o
    number-alike (sucᴸ a)        h o = number-alike a h (less-one o)
    number-alike (choiceᴺ i l r) h o = choices (number-alike l h o) (number-alike r h o)
    number-alike failᴺ           h o = refl

    list-alike : (cs : List Natᴸ) {as bs : List Natᴸ} → ((o : Left) → list o as ≡ list o bs) → (o : Left) → list o (cs ++ as) ≡ list o (cs ++ bs)
    list-alike []       h o = h o
    list-alike (c ∷ cs) h o = number-alike c (list-alike cs h) o

    -- Generated addition reads its first argument and then its second.
    sum-read : (s : Supply) (a b : Natᴸ) (as : List Natᴸ) (o : Left) → number o ((s +ᴸ a) b) as ≡ number o a (b ∷ as)
    sum-read s zeroᴸ           b as o = refl
    sum-read s (sucᴸ a)        b as o = sum-read (left (left s)) a b as (less-one o)
    sum-read s (choiceᴺ i l r) b as o = choices (sum-read s l b as o) (sum-read s r b as o)
    sum-read s failᴺ           b as o = refl

    run-read : (g : Sum Γ) (s : Supply) (γ : Envᴸ Γ) (as : List Natᴸ) (o : Left) → number o (run g s γ) as ≡ list o (values γ (items g) ++ as)
    run-read nil     s γ as o = refl
    run-read (up g)  s γ as o = run-read g (left s) γ as (less-one o)
    run-read (at x)  s γ as o = refl
    run-read (g ⊕ h) s γ as o = trans (sum-read (left s) (run g s₁ γ) (run h s₂ γ) as o)
      (trans (run-read g s₁ γ (run h s₂ γ ∷ as) o)
      (trans (list-alike (values γ (items g)) (run-read h s₂ γ as) o)
             (cong (list o) (sym (values-++ γ (items g) (items h) as)))))
      where
      s₁ = left (right s)
      s₂ = left (right (right s))

  -- The generated subtraction wraps one `less` around the rest for each unit. So the
  -- tree is that of the number that it subtracts, and a failure shows only at its end.
  module Subtracting (s₁ : Supply) (p : Pairᴸ) where

    open Reading (observePair p)

    wrapped : Nat → Natᴸ → Natᴸ
    wrapped zero    a = a
    wrapped (suc j) a = wrapped j (lessᴸ [] a)

    -- The supply of `less` isn't used.
    any-supply : (s s′ : Supply) (a : Natᴸ) → lessᴸ s a ≡ lessᴸ s′ a
    any-supply s s′ zeroᴸ           = refl
    any-supply s s′ (sucᴸ a)        = refl
    any-supply s s′ (choiceᴺ i l r) = numbers (any-supply s s′ l) (any-supply s s′ r)
      where
      numbers : {l l′ r r′ : Natᴸ} → l ≡ l′ → r ≡ r′ → choiceᴺ i l r ≡ choiceᴺ i l′ r′
      numbers refl refl = refl
    any-supply s s′ failᴺ           = refl

    wrapped-choice : (j : Nat) (i : ID) (l r : Natᴸ) → wrapped j (choiceᴺ i l r) ≡ choiceᴺ i (wrapped j l) (wrapped j r)
    wrapped-choice zero    i l r = refl
    wrapped-choice (suc j) i l r = wrapped-choice j i (lessᴸ [] l) (lessᴸ [] r)

    wrapped-fail : (j : Nat) → wrapped j failᴺ ≡ failᴺ
    wrapped-fail zero    = refl
    wrapped-fail (suc j) = wrapped-fail j

    after : Nat → Nat → Left
    after t zero    = just t
    after t (suc j) = less-one (after t j)

    settle-tree : Natᴸ → Tree (Nat × Nat)
    settle-tree a = observePair (settledᴸ s₁ a p)

    number-left : (t j : Nat) → settle-tree (wrapped j (numᴸ t)) ≡ done (after t j)
    number-left zero    zero    = refl
    number-left (suc t) zero    = refl
    number-left zero    (suc j) = trans (cong settle-tree (wrapped-fail j)) (sym (cong done (none j)))
      where
      none : (j : Nat) → after zero (suc j) ≡ nothing
      none zero    = refl
      none (suc j) = cong less-one (none j)
    number-left (suc t) (suc j) = trans (number-left t j) (cong done (sym (one-less j)))
      where
      one-less : (j : Nat) → after (suc t) (suc j) ≡ after t j
      one-less zero    = refl
      one-less (suc j) = cong less-one (one-less j)

    minus-tree : (t : Nat) (n : Natᴸ) (j : Nat) (s : Supply) → settle-tree (wrapped j (minusᴸ s (numᴸ t) n)) ≡ number (after t j) n []
    minus-tree t zeroᴸ           j s = number-left t j
    minus-tree t (sucᴸ n)        j s = trans (cong (λ a → settle-tree (wrapped j a)) (any-supply (left s) [] (minusᴸ (left (left (right s))) (numᴸ t) n))) (minus-tree t n (suc j) (left (left (right s))))
    minus-tree t (choiceᴺ i l r) j s = trans (cong settle-tree (wrapped-choice j i _ _)) (choices (minus-tree t l j s) (minus-tree t r j s))
    minus-tree t failᴺ           j s = cong settle-tree (wrapped-fail j)

module _ (γ : Envᴸ Γ) {A : Set} (ks : List ID) (T : Tree A) where

  open Reading T

  plain-erased : (t : Tree A) → erase (plain γ ks T t) ≡ t
  plain-erased (ret v)        = refl
  plain-erased (choice i l r) = choices (plain-erased l) (plain-erased r)
  plain-erased fail           = refl

  items-erased  : (o : Left) (us : List (Item Γ)) → erase (items-tree γ ks T o us) ≡ list o (values γ us)
  number-erased : (o : Left) (a : Natᴸ) (us : List (Item Γ)) → erase (number-tree γ ks T o a us) ≡ number o a (values γ us)
  items-erased (just zero)    [] = plain-erased T
  items-erased (just (suc _)) [] = refl
  items-erased nothing        [] = refl
  items-erased o (unit ∷ us) = items-erased (less-one o) us
  items-erased o (at x ∷ us) = number-erased o (valueᴸ x γ) us
  number-erased o zeroᴸ           us = items-erased o us
  number-erased o (sucᴸ a)        us = number-erased (less-one o) a us
  number-erased o (choiceᴺ i l r) us = choices (number-erased o l us) (number-erased o r us)
  number-erased o failᴺ           us = refl

erased : (g : Sum Γ) (s : Supply) (t : Nat) (γ : Envᴸ Γ) (p : Pairᴸ) (ks : List ID) → erase (hinted g t γ p ks) ≡ guarded g s t γ p
erased g s t γ p ks = trans (items-erased γ ks (observePair p) (just t) (items g))
  (sym (trans (minus-tree t (run g place γ) 0 (left (left (right s))))
       (trans (run-read g place γ [] (just t)) (cong (list (just t)) (no-more (values γ (items g)))))))
  where
  open Reading (observePair p)
  open Subtracting (left s) p
  place = left (right (right (left (right s))))

------------------------------------------------------------------------
-- 2. What a success below pays

module _ (γ : Envᴸ Γ) (e : Assignment) where

  -- Under `e` the items make `r`.
  Makes : List (Item Γ) → Nat → Set
  Makes []          r = zero ≡ r
  Makes (unit ∷ us) r = Σ Nat λ q → Makes us q × (suc q ≡ r)
  Makes (at x ∷ us) r = Σ Nat λ v → Σ Nat λ q → Worth e (valueᴸ x γ) v × (Makes us q × ((v + q) ≡ r))

  private
    less-one-was : (o : Left) (r : Nat) → less-one o ≡ just r → o ≡ just (suc r)
    less-one-was (just (suc q)) r p = cong (λ { nothing → nothing ; (just n) → just (suc n) }) p

  module _ {A : Set} (ks : List ID) (T : Tree A) where

    pays        : (o : Left) (us : List (Item Γ)) (w : A) → Follows e (erase (items-tree γ ks T o us)) w → Σ Nat λ r → (o ≡ just r) × Makes us r
    pays-number : (o : Left) (a : Natᴸ) (us : List (Item Γ)) (w : A) → Follows e (erase (number-tree γ ks T o a us)) w
                → Σ Nat λ v → Σ Nat λ q → (o ≡ just (v + q)) × (Worth e a v × Makes us q)
    pays (just zero)    [] w f = 0 , refl , refl
    pays (just (suc _)) [] w ()
    pays nothing        [] w ()
    pays o (unit ∷ us) w f = let r , x , m = pays (less-one o) us w f in suc r , less-one-was o r x , r , m , refl
    pays o (at x ∷ us) w f = let v , q , y , p , m = pays-number o (valueᴸ x γ) us w f in v + q , y , v , q , p , m , refl
    pays-number o zeroᴸ    us w f = let r , x , m = pays o us w f in 0 , r , x , refl , m
    pays-number o (sucᴸ a) us w f = let v , q , x , p , m = pays-number (less-one o) a us w f in suc v , q , less-one-was o (v + q) x , p , m
    pays-number o (choiceᴺ i l r) us w f = by (e i) f
      where
      by : (b : Bool) → FollowsC b e (erase (number-tree γ ks T o l us)) (erase (number-tree γ ks T o r us)) w
         → Σ Nat λ v → Σ Nat λ q → (o ≡ just (v + q)) × (WorthC b e l r v × Makes us q)
      by false = pays-number o l us w
      by true  = pays-number o r us w
    pays-number o failᴺ us w ()

  ----------------------------------------------------------------------
  -- 3. So the bits are needed.

  private
    +-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
    +-suc zero    b = refl
    +-suc (suc a) b = cong suc (+-suc a b)
    +-comm : (a b : Nat) → a + b ≡ b + a
    +-comm zero    zero    = refl
    +-comm zero    (suc b) = cong suc (+-comm zero b)
    +-comm (suc a) b       = trans (cong suc (+-comm a b)) (sym (+-suc b a))
    +-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
    +-assoc zero    b c = refl
    +-assoc (suc a) b c = cong suc (+-assoc a b c)
    -- One of several goes to the others of its kind.
    aside : (v q m : Nat) → v + (q + m) ≡ q + (v + m)
    aside v q m = trans (sym (+-assoc v q m)) (trans (cong (_+ m) (+-comm v q)) (+-assoc q v m))

    ≤-+ : (a b c : Nat) → a ≤ b → (a + c) ≤ (b + c)
    ≤-+ zero    zero    c p = ≤-refl c
    ≤-+ zero    (suc b) c p = ≤-suc c (b + c) (≤-+ zero b c tt)
    ≤-+ (suc a) (suc b) c p = ≤-+ a b c p

    ≤-trans : (a b c : Nat) → a ≤ b → b ≤ c → a ≤ c
    ≤-trans zero    b       c       p q = tt
    ≤-trans (suc a) (suc b) (suc c) p q = ≤-trans a b c p q

    ≤-both : (a b c d : Nat) → a ≤ b → c ≤ d → (a + c) ≤ (b + d)
    ≤-both a b c d p q = ≤-trans (a + c) (b + c) (b + d) (≤-+ a b c p)
      (subst (λ x → (b + c) ≤ x) (+-comm d b) (subst (λ x → x ≤ (d + b)) (+-comm c b) (≤-+ c d b q)))

    -- Two variables at one place are one, and here only their values matter.
    at-place : (Δ : Ctx) → Envᴸ Δ → Nat → Natᴸ
    at-place ∅             δ       k       = failᴺ
    at-place (Δ ▸ nat)     (δ , a) zero    = a
    at-place (Δ ▸ (_ ⊗ _)) (δ , a) zero    = failᴺ
    at-place (Δ ▸ _)       (δ , a) (suc k) = at-place Δ δ k

    value-at : {Δ : Ctx} (x : Var Δ nat) (δ : Envᴸ Δ) → valueᴸ x δ ≡ at-place Δ δ (position x)
    value-at here              δ       = refl
    value-at (there {σ = nat}   x) (δ , _) = value-at x δ
    value-at (there {σ = _ ⊗ _} x) (δ , _) = value-at x δ

    equal-right : (a b : Nat) → equal a b ≡ true → a ≡ b
    equal-right zero    zero    p = refl
    equal-right (suc a) (suc b) p = cong suc (equal-right a b p)

    same-value : {Δ : Ctx} (δ : Envᴸ Δ) (x y : Var Δ nat) → same x y ≡ true → valueᴸ x δ ≡ valueᴸ y δ
    same-value {Δ} δ x y p = trans (value-at x δ) (trans (cong (at-place Δ δ) (equal-right _ _ p)) (sym (value-at y δ)))

    add-within : (p q : Range) (v w : Nat) → Within p v → Within q w → Within (add-ranges p q) (v + w)
    add-within (just (a , b)) (just (c , d)) v w (x , y) (z , u) = ≤-both a v c w x z , ≤-both v b w d y u

    shifted : (p : Range) (v : Nat) → Within p v → Within (shift p) (suc v)
    shifted (just _) v w = w

  -- The copies of one variable on the one side, all other items on the other
  apart : (x : Var Γ nat) (v : Nat) → Worth e (valueᴸ x γ) v → (us : List (Item Γ)) (r : Nat) → Makes us r
        → Σ Nat λ q → Within (others γ x us) q × ((q + times (count γ x us) v) ≡ r)
  apart x v p []          r m = 0 , (tt , tt) , m
  apart x v p (unit ∷ us) r (q , m , u) = let z , w , k = apart x v p us q m in suc z , shifted (others γ x us) z w , trans (cong suc k) u
  apart x v p (at y ∷ us) r (u , q , a , m , k) = by (same x y) (λ s → worth-once e (valueᴸ x γ) u v (subst (λ n → Worth e n u) (sym (same-value γ x y s)) a) p)
    where
    rest = apart x v p us q m
    z = fst rest
    by : (b : Bool) → (b ≡ true → u ≡ v) → Σ Nat λ q → Within (others-at γ b y (others γ x us)) q × ((q + times (one-more b (count γ x us)) v) ≡ r)
    by true  s = z , fst (snd rest) , trans (sym (aside v z _)) (trans (cong (v +_) (snd (snd rest))) (trans (cong (_+ q) (sym (s refl))) k))
    by false _ = u + z , add-within (range (valueᴸ y γ)) (others γ x us) u z (in-range e (valueᴸ y γ) u a) (fst (snd rest))
               , trans (+-assoc u z _) (trans (cong (u +_) (snd (snd rest))) k)

  private
    both-true : {a b : Bool} → a ≡ true → b ≡ true → (a && b) ≡ true
    both-true refl refl = refl

  it-fits : (p : Range) (c r v q : Nat) → Within p q → (q + times c v) ≡ r → fits p c r v ≡ true
  it-fits (just (a , b)) c r v q (x , y) k = both-true
    (at-most-true (a + times c v) r (subst ((a + times c v) ≤_) k (≤-+ a q (times c v) x)))
    (at-most-true r (b + times c v) (subst (_≤ (b + times c v)) k (≤-+ q b (times c v) y)))

  private
    all-of-both : (bs cs : Bits) → Agree e bs → Agree e cs → Agree e (all-of bs cs)
    all-of-both (just bs) (just cs) = each-++ bs

  -- `js` is a part of `is`. Each of its variables has a value.
  collected : (r : Nat) (us js : List (Item Γ)) (q : Nat) → Makes us r → Makes js q → Agree e (collect γ r us js)
  collected r us []          q m n = tt
  collected r us (unit ∷ js) q m (q′ , n , _) = collected r us js q′ m n
  collected r us (at x ∷ js) q m (v , q′ , p , n , _) = by (count γ x js) (collected r us js q′ m n)
    where
    by : (c : Nat) {cs : Bits} → Agree e cs → Agree e (collect-at γ c (bits-for γ r us x) cs)
    by (suc _) h = h
    by zero {cs} h = let z , w , k = apart x v p us r m in
      all-of-both (bits-for γ r us x) cs (needed-right e _ (valueᴸ x γ) v p (it-fits (others γ x us) (count γ x us) r v z w k)) h

  bits-right : (o : Left) (us : List (Item Γ)) (r : Nat) → o ≡ just r → Makes us r → Agree e (bits γ o us)
  bits-right (just q) us r p m = collected q us us r (subst (Makes us) (cong (λ { nothing → r ; (just n) → n }) (sym p)) m) m

------------------------------------------------------------------------
-- 4. The same as constraints of the solver

unknown-right : (ks : List ID) (i : ID) (x : Unknown (size ks)) → unknown-of ks i ≡ just x → key ks x ≡ i
unknown-right (j ∷ ks) i x p = by (sameID j i) (same-key j i) (unknown-of ks i) (unknown-right ks i) x p
  where
  -- From an equation of two results to what is wanted of the second one
  onto : {n : Nat} (P : Unknown n → Set) {y x : Unknown n} → just y ≡ just x → P y → P x
  onto P {y} q h = subst (λ { nothing → ⊤ ; (just z) → P z }) q h
  by : (b : Bool) → (b ≡ true → j ≡ i) → (m : Maybe (Unknown (size ks))) → ((y : Unknown (size ks)) → m ≡ just y → key ks y ≡ i)
     → (x : Unknown (size (j ∷ ks))) → among j ks b m ≡ just x → key (j ∷ ks) x ≡ i
  by true  s m        h x q = onto (λ z → key (j ∷ ks) z ≡ i) q (s refl)
  by false s (just y) h x q = onto (λ z → key (j ∷ ks) z ≡ i) q (h y refl)
  by false s nothing  h x ()

module _ {A : Set} (ks : List ID) (e : Assignment) where

  private
    n = size ks
    ρ = row {A} n (key ks) e

  atoms-hold : (bs : List (ID × Bool)) → Each (Has e) bs → All n ρ (atoms ks bs)
  atoms-hold []             h = tt
  atoms-hold ((i , b) ∷ bs) (p , h) = by (unknown-of ks i) (unknown-right ks i)
    where
    by : (m : Maybe (Unknown n)) → ((x : Unknown n) → m ≡ just x → key ks x ≡ i) → All n ρ (atom m b (atoms ks bs))
    by nothing  _ = atoms-hold bs h
    by (just x) k = trans (look-tabulate n (λ y → e (key ks y)) x) (trans (cong e (k x refl)) p) , atoms-hold bs h

  announced : (bs : Bits) → Agree e bs → All n ρ (announce ks bs)
  announced (just bs) h = atoms-hold bs h

module _ (γ : Envᴸ Γ) {A : Set} (ks : List ID) (T : Tree A) where

  private
    J = Justified {A} (size ks) (key ks)

    plain-justified : (t : Tree A) → J (plain γ ks T t)
    plain-justified (ret _)        = tt
    plain-justified (choice i l r) = plain-justified l , plain-justified r
    plain-justified fail           = tt

  items-justified  : (o : Left) (us : List (Item Γ)) → J (items-tree γ ks T o us)
  number-justified : (o : Left) (a : Natᴸ) (us : List (Item Γ)) → J (number-tree γ ks T o a us)
  items-justified (just zero)    [] = plain-justified T
  items-justified (just (suc _)) [] = tt
  items-justified nothing        [] = tt
  items-justified o (unit ∷ us) = items-justified (less-one o) us
  items-justified o (at x ∷ us) =
    (λ e w f → let r , k , m = pays γ e ks T o (at x ∷ us) w f in announced {A} ks e (bits γ o (at x ∷ us)) (bits-right γ e o (at x ∷ us) r k m))
    , number-justified o (valueᴸ x γ) us
  number-justified o zeroᴸ           us = items-justified o us
  number-justified o (sucᴸ a)        us = number-justified (less-one o) a us
  number-justified o (choiceᴺ i l r) us = number-justified o l us , number-justified o r us
  number-justified o failᴺ           us = tt

justified : (g : Sum Γ) (t : Nat) (γ : Envᴸ Γ) (p : Pairᴸ) (ks : List ID) → Justified (size ks) (key ks) (hinted g t γ p ks)
justified g t γ p ks = items-justified γ ks (observePair p) (just t) (items g)

------------------------------------------------------------------------
-- 5. The tree reads nothing but unknowns, if the list has the keys of the numbers and of
-- what follows. This is needed for the status only.

module _ (ks : List ID) where

  Known-key : ID → Set
  Known-key i = Σ (Unknown (size ks)) λ x → key ks x ≡ i

  Coveredᴺ : Natᴸ → Set
  Coveredᴺ zeroᴸ           = ⊤
  Coveredᴺ (sucᴸ a)        = Coveredᴺ a
  Coveredᴺ (choiceᴺ i l r) = Known-key i × (Coveredᴺ l × Coveredᴺ r)
  Coveredᴺ failᴺ           = ⊤

  Coveredᵀ : {A : Set} → Tree A → Set
  Coveredᵀ (ret _)        = ⊤
  Coveredᵀ (choice i l r) = Known-key i × (Coveredᵀ l × Coveredᵀ r)
  Coveredᵀ fail           = ⊤

  module _ (γ : Envᴸ Γ) (inside : (x : Var Γ nat) → Coveredᴺ (valueᴸ x γ)) {A : Set} (T : Tree A) (after : Coveredᵀ T) where

    private
      C = Closed {A} (size ks) (key ks)

      plain-closed : (t : Tree A) → Coveredᵀ t → C (plain γ ks T t)
      plain-closed (ret _)        c = tt
      plain-closed (choice i l r) (k , cl , cr) = k , plain-closed l cl , plain-closed r cr
      plain-closed fail           c = tt

    items-closed  : (o : Left) (us : List (Item Γ)) → C (items-tree γ ks T o us)
    number-closed : (o : Left) (a : Natᴸ) (us : List (Item Γ)) → Coveredᴺ a → C (number-tree γ ks T o a us)
    items-closed (just zero)    [] = plain-closed T after
    items-closed (just (suc _)) [] = tt
    items-closed nothing        [] = tt
    items-closed o (unit ∷ us) = items-closed (less-one o) us
    items-closed o (at x ∷ us) = number-closed o (valueᴸ x γ) us (inside x)
    number-closed o zeroᴸ           us c = items-closed o us
    number-closed o (sucᴸ a)        us c = number-closed (less-one o) a us c
    number-closed o (choiceᴺ i l r) us (k , cl , cr) = k , number-closed o l us cl , number-closed o r us cr
    number-closed o failᴺ           us c = tt

  -- The numbers of an environment. A pair in it can't be read by a sum.
  Coveredᴱ : (Γ : Ctx) → Envᴸ Γ → Set
  Coveredᴱ ∅             γ       = ⊤
  Coveredᴱ (Γ ▸ nat)     (γ , a) = Coveredᴱ Γ γ × Coveredᴺ a
  Coveredᴱ (Γ ▸ (_ ⊗ _)) (γ , _) = Coveredᴱ Γ γ

  covered-value : {Γ : Ctx} (γ : Envᴸ Γ) → Coveredᴱ Γ γ → (x : Var Γ nat) → Coveredᴺ (valueᴸ x γ)
  covered-value γ       (_ , c) here                  = c
  covered-value (γ , _) (h , _) (there {σ = nat} x)   = covered-value γ h x
  covered-value (γ , _) h       (there {σ = _ ⊗ _} x) = covered-value γ h x

  numeral-covered : (n : Nat) → Coveredᴺ (numᴸ n)
  numeral-covered zero    = tt
  numeral-covered (suc n) = numeral-covered n

  bound-covered : {A B : Set} (t : Tree A) (k : A → Tree B) → Coveredᵀ t → ((a : A) → Coveredᵀ (k a)) → Coveredᵀ (t >>=ᵀ k)
  bound-covered (ret a)        k c h = h a
  bound-covered (choice i l r) k (x , cl , cr) h = x , bound-covered l k cl h , bound-covered r k cr h
  bound-covered fail           k c h = tt

  number-covered : (a : Natᴸ) → Coveredᴺ a → Coveredᵀ (observeNat a)
  number-covered zeroᴸ           c = tt
  number-covered (sucᴸ a)        c = bound-covered (observeNat a) _ (number-covered a c) λ _ → tt
  number-covered (choiceᴺ i l r) (k , cl , cr) = k , number-covered l cl , number-covered r cr
  number-covered failᴺ           c = tt

  pair-covered : (a b : Natᴸ) → Coveredᴺ a → Coveredᴺ b → Coveredᵀ (observePair (pairᴸ a b))
  pair-covered a b c d = bound-covered (observeNat a) _ (number-covered a c) λ _ → bound-covered (observeNat b) _ (number-covered b d) λ _ → tt

-- A longer list of keys
known-first : (us js : List ID) (i : ID) → Known-key us i → Known-key (us ++ js) i
known-first (k ∷ us) js i (inl _ , p) = inl tt , p
known-first (k ∷ us) js i (inr x , p) = let y , q = known-first us js i (x , p) in inr y , q

known-second : (us js : List ID) (i : ID) → Known-key js i → Known-key (us ++ js) i
known-second []       js i k = k
known-second (_ ∷ us) js i k = let y , q = known-second us js i k in inr y , q

covered-more : (us js : List ID) → ((i : ID) → Known-key us i → Known-key js i) → (a : Natᴸ) → Coveredᴺ us a → Coveredᴺ js a
covered-more us js f zeroᴸ           c = tt
covered-more us js f (sucᴸ a)        c = covered-more us js f a c
covered-more us js f (choiceᴺ i l r) (k , cl , cr) = f i k , covered-more us js f l cl , covered-more us js f r cr
covered-more us js f failᴺ           c = tt

own-keys : (a : Natᴸ) → Coveredᴺ (keysᴺ a) a
own-keys zeroᴸ           = tt
own-keys (sucᴸ a)        = own-keys a
own-keys (choiceᴺ i l r) = (inl tt , refl)
  , covered-more (keysᴺ l) (i ∷ (keysᴺ l ++ keysᴺ r)) (λ j k → later j (known-first (keysᴺ l) (keysᴺ r) j k)) l (own-keys l)
  , covered-more (keysᴺ r) (i ∷ (keysᴺ l ++ keysᴺ r)) (λ j k → later j (known-second (keysᴺ l) (keysᴺ r) j k)) r (own-keys r)
  where
  later : (j : ID) → Known-key (keysᴺ l ++ keysᴺ r) j → Known-key (i ∷ (keysᴺ l ++ keysᴺ r)) j
  later j (x , p) = inr x , p
own-keys failᴺ           = tt
