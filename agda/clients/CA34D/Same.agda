{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34D: what CA31R's client can know of four members. The answer to a pair or a triple question, in
-- any order and with repetitions, is one of the fourteen numbers of CA33E. So two families with the same
-- fourteen numbers get the same answers. And two families with the same answers get the same limits, also if
-- one is of blocks and the other one of finite sets. CA31R.Right has this for one kind of members.
module CA34D.Same where

open import Kics.Base
open import Kics.Bag using (Discrete ; subst ; sym ; trans ; cong)
open import CA13H.Language using (Var ; _⇔_)
open import CA15C.Finite using (size)
open import CA31E.Splits using (sum)
open import CA28P.Lists using (Listing)
open import CA29D.Forest using (Family ; at)
open import CA30E.Grow using (each)
open import CA30R.Ledger
open import CA30R.Spend using (Question ; pair ; triple ; module Solve)
open import CA31E.Resume using (unasked)
open import CA31R.Splits
open import CA31R.Tight
open import CA31R.Client using (module Clients)
open import CA32P.Escape using (p₁ ; p₂ ; p₃ ; p₄)
open import CA32P.Four using () renaming (module General to Numbers)
open import CA33E.Interval
open import CA33E.Right using (module Interval)

private
  _or_ : Bool → Bool → Bool
  true  or _ = true
  false or b = b

------------------------------------------------------------------------
-- 1. The members that a question names

Members : Set
Members = Var 4 → Bool

private
  same : (n : Nat) → Var n → Var n → Bool
  same zero    () _
  same (suc n) (inl _) (inl _) = true
  same (suc n) (inl _) (inr _) = false
  same (suc n) (inr _) (inl _) = false
  same (suc n) (inr i) (inr j) = same n i j

  same-is : (n : Nat) (i j : Var n) → same n i j ≡ true → i ≡ j
  same-is zero    () _ _
  same-is (suc n) (inl _) (inl _) _ = refl
  same-is (suc n) (inl _) (inr _) ()
  same-is (suc n) (inr _) (inl _) ()
  same-is (suc n) (inr i) (inr j) e = cong inr (same-is n i j e)

  same-self : (n : Nat) (i : Var n) → same n i i ≡ true
  same-self zero    ()
  same-self (suc n) (inl _) = refl
  same-self (suc n) (inr i) = same-self n i

named-in : Question 4 → Members
named-in (pair a b)     i = same 4 a i or same 4 b i
named-in (triple a b c) i = (same 4 a i or same 4 b i) or same 4 c i

-- The number for these members. No question names none or all four.
number-for : Proper → (b₁ b₂ b₃ b₄ : Bool) → Nat
number-for c true  false false false = Proper.w c
number-for c false true  false false = Proper.x c
number-for c false false true  false = Proper.y c
number-for c false false false true  = Proper.z c
number-for c true  true  false false = Proper.wx c
number-for c true  false true  false = Proper.wy c
number-for c true  false false true  = Proper.wz c
number-for c false true  true  false = Proper.xy c
number-for c false true  false true  = Proper.xz c
number-for c false false true  true  = Proper.yz c
number-for c true  true  true  false = Proper.wxy c
number-for c true  true  false true  = Proper.wxz c
number-for c true  false true  true  = Proper.wyz c
number-for c false true  true  true  = Proper.xyz c
number-for c false false false false = 0
number-for c true  true  true  true  = 0

-- The answer to a question, from the fourteen numbers alone
answer-from : Proper → Question 4 → Nat
answer-from c q = number-for c (named-in q p₁) (named-in q p₂) (named-in q p₃) (named-in q p₄)

private
  some-not-all : (b₁ b₂ b₃ b₄ : Bool) → Bool
  some-not-all true  true  true  true  = false
  some-not-all false false false false = false
  some-not-all _     _     _     _     = true

  _and_ : Bool → Bool → Bool
  true  and b = b
  false and _ = false

  for-all : (n : Nat) → (Var n → Bool) → Bool
  for-all zero    f = true
  for-all (suc n) f = f (inl tt) and for-all n (λ i → f (inr i))

  both-true : (a b : Bool) → (a and b) ≡ true → (a ≡ true) × (b ≡ true)
  both-true true  b e = refl , e
  both-true false b ()

  each-one : (n : Nat) (f : Var n → Bool) → for-all n f ≡ true → (i : Var n) → f i ≡ true
  each-one zero    f e ()
  each-one (suc n) f e (inl _) = fst (both-true (f (inl tt)) (for-all n (λ i → f (inr i))) e)
  each-one (suc n) f e (inr i) = each-one n (λ i → f (inr i)) (snd (both-true (f (inl tt)) (for-all n (λ i → f (inr i))) e)) i

  proper-question : Question 4 → Bool
  proper-question q = some-not-all (named-in q p₁) (named-in q p₂) (named-in q p₃) (named-in q p₄)

  all-proper : (q : Question 4) → proper-question q ≡ true
  all-proper (pair a b)     = each-one 4 (λ b → proper-question (pair a b)) (each-one 4 (λ a → for-all 4 (λ b → proper-question (pair a b))) refl a) b
  all-proper (triple a b c) = each-one 4 (λ c → proper-question (triple a b c)) (each-one 4 (λ b → for-all 4 (λ c → proper-question (triple a b c)))
    (each-one 4 (λ a → for-all 4 (λ b → for-all 4 (λ c → proper-question (triple a b c)))) refl a) b) c

module Determined {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
                  (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
                  (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Interval d Shows listed meet meet-exact number number-right using (numbers)
  open Numbers d Shows listed meet meet-exact number number-right using (same-number)

  answer : {n : Nat} → Family X n → Question n → Nat
  answer xs (pair a b)     = number (meet (at xs a) (at xs b))
  answer xs (triple a b c) = number (meet (meet (at xs a) (at xs b)) (at xs c))

  module _ (xs : Family X 4) where
    private
      a = at xs p₁
      b = at xs p₂
      c = at xs p₃
      e = at xs p₄

    numbers-of : Proper
    numbers-of = numbers a b c e

    -- An element that all of these members show, and a member that shows just such elements
    In : Members → A → Set
    In m v = (i : Var 4) → m i ≡ true → Shows (at xs i) v

    Is : X → Members → Set
    Is x m = (v : A) → Shows x v ⇔ In m v

    private
      one : (i : Var 4) → Is (at xs i) (same 4 i)
      one i v = (λ s j t → subst (λ k → Shows (at xs k) v) (same-is 4 i j t) s) , λ h → h i (same-self 4 i)

      more : (x y : X) (m n : Members) → Is x m → Is y n → Is (meet x y) (λ i → m i or n i)
      more x y m n h k v = (λ s i t → by i (m i) refl t (fst (meet-exact x y v) s))
                         , λ g → snd (meet-exact x y v) (snd (h v) (λ i t → g i (subst (λ b → (b or n i) ≡ true) (sym t) refl)) , snd (k v) λ i t → g i (right (m i) (n i) t))
        where
        by : (i : Var 4) (b : Bool) → m i ≡ b → (b or n i) ≡ true → Shows x v × Shows y v → Shows (at xs i) v
        by i true  t _ (p , _) = fst (h v) p i t
        by i false _ t (_ , q) = fst (k v) q i t
        right : (b c : Bool) → c ≡ true → (b or c) ≡ true
        right true  c _ = refl
        right false c t = t

      asked : (q : Question 4) → Σ X λ x → (number x ≡ answer xs q) × Is x (named-in q)
      asked (pair i j)     = _ , refl , more _ _ _ _ (one i) (one j)
      asked (triple i j k) = _ , refl , more _ _ _ _ (more _ _ _ _ (one i) (one j)) (one k)

      If : Bool → Set → Set
      If true  P = P
      If false P = ⊤

      These : (b₁ b₂ b₃ b₄ : Bool) → A → Set
      These b₁ b₂ b₃ b₄ v = If b₁ (Shows a v) × (If b₂ (Shows b v) × (If b₃ (Shows c v) × If b₄ (Shows e v)))

      to-these : (m : Members) (v : A) → In m v ⇔ These (m p₁) (m p₂) (m p₃) (m p₄) v
      to-these m v = (λ h → use p₁ h , use p₂ h , use p₃ h , use p₄ h) , back
        where
        use : (i : Var 4) → In m v → If (m i) (Shows (at xs i) v)
        use i h = by (m i) refl
          where
          by : (b : Bool) → m i ≡ b → If b (Shows (at xs i) v)
          by true  t = h i t
          by false _ = tt
        out : {P : Set} (b : Bool) → b ≡ true → If b P → P
        out true  _ p = p
        out false () _
        back : These (m p₁) (m p₂) (m p₃) (m p₄) v → In m v
        back (_ , _ , _ , r) (inl _)                   t = out _ t r
        back (_ , _ , r , _) (inr (inl _))             t = out _ t r
        back (_ , r , _ , _) (inr (inr (inl _)))       t = out _ t r
        back (r , _ , _ , _) (inr (inr (inr (inl _)))) t = out _ t r
        back _               (inr (inr (inr (inr ()))))

      two : (x y : X) (v : A) → Shows (meet x y) v ⇔ (Shows x v × Shows y v)
      two = meet-exact

      three : (x y z : X) (v : A) → Shows (meet (meet x y) z) v ⇔ (Shows x v × (Shows y v × Shows z v))
      three x y z v = (λ s → let p , r = fst (meet-exact _ _ v) s ; p , q = fst (meet-exact x y v) p in p , q , r)
                    , λ (p , q , r) → snd (meet-exact _ _ v) (snd (meet-exact x y v) (p , q) , r)

      -- The member that has the number, for each choice
      by-choice : (x : X) (b₁ b₂ b₃ b₄ : Bool) → some-not-all b₁ b₂ b₃ b₄ ≡ true → ((v : A) → Shows x v ⇔ These b₁ b₂ b₃ b₄ v) → number x ≡ number-for numbers-of b₁ b₂ b₃ b₄
      by-choice x true  false false false _ h = same-number x a λ v → (λ s → fst (fst (h v) s)) , λ p → snd (h v) (p , tt , tt , tt)
      by-choice x false true  false false _ h = same-number x b λ v → (λ s → fst (snd (fst (h v) s))) , λ p → snd (h v) (tt , p , tt , tt)
      by-choice x false false true  false _ h = same-number x c λ v → (λ s → fst (snd (snd (fst (h v) s)))) , λ p → snd (h v) (tt , tt , p , tt)
      by-choice x false false false true  _ h = same-number x e λ v → (λ s → snd (snd (snd (fst (h v) s)))) , λ p → snd (h v) (tt , tt , tt , p)
      by-choice x true  true  false false _ h = same-number x _ λ v → (λ s → let p , q , _ , _ = fst (h v) s in snd (two a b v) (p , q)) , λ s → let p , q = fst (two a b v) s in snd (h v) (p , q , tt , tt)
      by-choice x true  false true  false _ h = same-number x _ λ v → (λ s → let p , _ , q , _ = fst (h v) s in snd (two a c v) (p , q)) , λ s → let p , q = fst (two a c v) s in snd (h v) (p , tt , q , tt)
      by-choice x true  false false true  _ h = same-number x _ λ v → (λ s → let p , _ , _ , q = fst (h v) s in snd (two a e v) (p , q)) , λ s → let p , q = fst (two a e v) s in snd (h v) (p , tt , tt , q)
      by-choice x false true  true  false _ h = same-number x _ λ v → (λ s → let _ , p , q , _ = fst (h v) s in snd (two b c v) (p , q)) , λ s → let p , q = fst (two b c v) s in snd (h v) (tt , p , q , tt)
      by-choice x false true  false true  _ h = same-number x _ λ v → (λ s → let _ , p , _ , q = fst (h v) s in snd (two b e v) (p , q)) , λ s → let p , q = fst (two b e v) s in snd (h v) (tt , p , tt , q)
      by-choice x false false true  true  _ h = same-number x _ λ v → (λ s → let _ , _ , p , q = fst (h v) s in snd (two c e v) (p , q)) , λ s → let p , q = fst (two c e v) s in snd (h v) (tt , tt , p , q)
      by-choice x true  true  true  false _ h = same-number x _ λ v → (λ s → let p , q , r , _ = fst (h v) s in snd (three a b c v) (p , q , r)) , λ s → let p , q , r = fst (three a b c v) s in snd (h v) (p , q , r , tt)
      by-choice x true  true  false true  _ h = same-number x _ λ v → (λ s → let p , q , _ , r = fst (h v) s in snd (three a b e v) (p , q , r)) , λ s → let p , q , r = fst (three a b e v) s in snd (h v) (p , q , tt , r)
      by-choice x true  false true  true  _ h = same-number x _ λ v → (λ s → let p , _ , q , r = fst (h v) s in snd (three a c e v) (p , q , r)) , λ s → let p , q , r = fst (three a c e v) s in snd (h v) (p , tt , q , r)
      by-choice x false true  true  true  _ h = same-number x _ λ v → (λ s → let _ , p , q , r = fst (h v) s in snd (three b c e v) (p , q , r)) , λ s → let p , q , r = fst (three b c e v) s in snd (h v) (tt , p , q , r)
      by-choice x false false false false ()
      by-choice x true  true  true  true  ()

    -- Each answer is one of the fourteen numbers, the one for the members that are named.
    answer-is : (q : Question 4) → answer xs q ≡ answer-from numbers-of q
    answer-is q = let x , n , h = asked q in trans (sym n)
      (by-choice x (named-in q p₁) (named-in q p₂) (named-in q p₃) (named-in q p₄) (all-proper q) λ v →
        (λ s → fst (to-these (named-in q) v) (fst (h v) s)) , λ t → snd (h v) (snd (to-these (named-in q) v) t))

------------------------------------------------------------------------
-- 2. Two families of members of two kinds

module _ {n : Nat} {X Y : Set} (meetˣ : X → X → X) (numberˣ : X → Nat) (xs : Family X n) (meetʸ : Y → Y → Y) (numberʸ : Y → Nat) (ys : Family Y n) (ns : Family Nat n)
         (pairs : (a b : Var n) → numberˣ (meetˣ (at xs a) (at xs b)) ≡ numberʸ (meetʸ (at ys a) (at ys b)))
         (triples : (a b c : Var n) → numberˣ (meetˣ (meetˣ (at xs a) (at xs b)) (at xs c)) ≡ numberʸ (meetʸ (meetʸ (at ys a) (at ys b)) (at ys c))) where

  private
    solvedˣ = Solve.solved meetˣ numberˣ xs ns
    solvedʸ = Solve.solved meetʸ numberʸ ys ns

  same-solved : (t : Ledger n) (q : Question n) → solvedˣ t q ≡ solvedʸ t q
  same-solved t (pair a b)     = cong (pair-solved t a b) (pairs a b)
  same-solved t (triple a b c) = cong (triple-solved t a b c) (triples a b c)

  same-limits : (steps : List Step) (period : Maybe Nat) (parts : List Nat) → each numberˣ xs ≡ ns → each numberʸ ys ≡ ns →
                Opened.after-parts meetˣ numberˣ steps period parts xs ≡ Opened.after-parts meetʸ numberʸ steps period parts ys
  same-limits steps period parts e f = trans (cong (λ ns → limits-of meetˣ numberˣ xs ns) e) (trans (whole meetˣ numberˣ xs)
    (trans (cong (λ w → C.best (fst w)) (same-answers (unasked ns) (bounds ns) (asked-in ns) (one-each ns) period solvedˣ solvedʸ same-solved (sum parts) start))
      (trans (sym (whole meetʸ numberʸ ys)) (sym (cong (λ ns → limits-of meetʸ numberʸ ys ns) f)))))
    where
    module C = Clients {Ledger n} Step (unasked ns)
    start : C.Client
    start = Tight.start meetˣ numberˣ xs ns steps period
    limits-of : {Z : Set} (meet : Z → Z → Z) (number : Z → Nat) (zs : Family Z n) (ns : Family Nat n) → Limits
    limits-of meet number zs ns = Tight.best meet number zs ns steps period (fst (Tight.add-all meet number zs ns steps period parts (Tight.start meet number zs ns steps period , 0)))
    whole : {Z : Set} (meet : Z → Z → Z) (number : Z → Nat) (zs : Family Z n) →
            limits-of meet number zs ns ≡ C.best (fst (Tight.resume meet number zs ns steps period (sum parts) (Tight.start meet number zs ns steps period)))
    whole meet number zs = cong (λ w → C.best (fst w))
      (parts-don't-matter (unasked ns) (bounds ns) (asked-in ns) (one-each ns) period (Solve.solved meet number zs ns) parts (Tight.start meet number zs ns steps period))
