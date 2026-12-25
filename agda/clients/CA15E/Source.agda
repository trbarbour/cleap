{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA15E, the fragment. A program draws unknowns, tests conjunctions of CA13H's
-- atoms, tests other things that the solver has no word for, and returns. What it means
-- is said by total valuations alone (`Way`). Its tree reads an unknown when it draws or
-- tests it. The hints are the conjunctions, moved up to where they are first certain,
-- and here they are justified.
module CA15E.Source where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run)
open import CA13H.Language
open import CA13H.Brute using (same; flip; passes)
open import CA13H.Enumerate using (passes-⇔)
open import CA15E.Assignments
open import CA15E.Prune
open import CA15E.Sound
open import CA15E.Settled

data Program (n : Nat) (A : Set) : Set where
  ret   : A → Program n A
  fail  : Program n A
  draw  : Var n → Program n A → Program n A → Program n A      -- `false` first
  guess : Var n → Program n A → Program n A                    -- draws, and goes on alike
  given : Problem n → Program n A → Program n A
  other : Var n → Var n → (Bool → Bool → Bool) → Program n A → Program n A

------------------------------------------------------------------------
-- The meaning, without keys, decisions, fuel or trees

Way  : {A : Set} (n : Nat) → Val n → Program n A → A → Set
WayB : {A : Set} (n : Nat) → Val n → Bool → Program n A → Program n A → A → Set
Way n ρ (ret w)         v = w ≡ v
Way n ρ fail            v = ⊥
Way n ρ (draw x p q)    v = WayB n ρ (look n ρ x) p q v
Way n ρ (guess x p)     v = Way n ρ p v
Way n ρ (given cs p)    v = All n ρ cs × Way n ρ p v
Way n ρ (other x y f p) v = (f (look n ρ x) (look n ρ y) ≡ true) × Way n ρ p v
WayB n ρ false p q v = Way n ρ p v
WayB n ρ true  p q v = Way n ρ q v

-- The constraints that every success of the program satisfies, as far as its text shows
-- them before the next draw with two different branches. One walk along the text.
certain : {n : Nat} {A : Set} → Program n A → Problem n
certain (ret _)         = []
certain fail            = []
certain (draw _ _ _)    = []
certain (guess _ p)     = certain p
certain (given cs p)    = cs ++ certain p
certain (other _ _ _ p) = certain p

certain-holds : {A : Set} (n : Nat) (ρ : Val n) (p : Program n A) (v : A) → Way n ρ p v → All n ρ (certain p)
certain-holds n ρ (ret _)         v w       = tt
certain-holds n ρ (draw _ _ _)    v w       = tt
certain-holds n ρ (guess _ p)     v w       = certain-holds n ρ p v w
certain-holds n ρ (given cs p)    v (a , w) = all-++ n ρ cs a (certain-holds n ρ p v w)
certain-holds n ρ (other _ _ _ p) v (_ , w) = certain-holds n ρ p v w

------------------------------------------------------------------------
-- The tree. A test reads its unknowns, each by its key, and then decides.

module _ {A : Set} {n : Nat} (key : Var n → ID) where

  read : Var n → (Bool → Hinted n A) → Hinted n A
  read x f = choice (key x) (f false) (f true)

  when : Bool → Hinted n A → Hinted n A
  when true  h = h
  when false h = fail

  -- A test of one bit, and a test of two
  one : Var n → (Bool → Bool) → Hinted n A → Hinted n A
  one x f h = read x λ a → when (f a) h

  two : Var n → Var n → (Bool → Bool → Bool) → Hinted n A → Hinted n A
  two x y f h = read x λ a → one y (f a) h

  test : Atom n → Hinted n A → Hinted n A
  test (x is b) = one x λ a → same a b
  test (x ≐ y)  = two x y same
  test (x ≢ y)  = two x y λ a b → flip (same a b)

  tests : Problem n → Hinted n A → Hinted n A
  tests []       h = h
  tests (c ∷ cs) h = test c (tests cs h)

  -- A hint in front, and one in front of each branch of a draw. So each constraint is
  -- told once on a path.
  hinted body : Program n A → Hinted n A
  hinted p = under (certain p) (body p)
  body (ret v)         = ret v
  body fail            = fail
  body (draw x p q)    = choice (key x) (hinted p) (hinted q)
  body (guess x p)     = choice (key x) (body p) (body p)
  body (given cs p)    = tests cs (body p)
  body (other x y f p) = two x y f (body p)

  -- What the reference searches
  tree : Program n A → Tree A
  tree p = erase (hinted p)

  ----------------------------------------------------------------------
  -- A path of the tree under an assignment is a way of the program under its row.

  module _ (e : Assignment) where

    private
      ρ = row {A} n key e

      seen : (x : Var n) → look n ρ x ≡ e (key x)
      seen = look-tabulate n λ x → e (key x)

      _↔_ : Set → Set → Set
      P ↔ Q = P ⇔ Q

      _then_ : {P Q R : Set} → P ⇔ Q → Q ⇔ R → P ⇔ R
      (f , g) then (h , i) = (λ p → h (f p)) , λ r → g (i r)

      self : {P : Set} → P ⇔ P
      self = (λ p → p) , λ p → p

    read-follows : (x : Var n) (f : Bool → Hinted n A) (v : A) → Follows e (erase (read x f)) v ⇔ Follows e (erase (f (look n ρ x))) v
    read-follows x f v = subst (λ b → FollowsC (e (key x)) e (erase (f false)) (erase (f true)) v ⇔ Follows e (erase (f b)) v) (sym (seen x)) (by (e (key x)))
      where
      by : (b : Bool) → FollowsC b e (erase (f false)) (erase (f true)) v ⇔ Follows e (erase (f b)) v
      by false = self
      by true  = self

    when-follows : (b : Bool) (h : Hinted n A) (v : A) → Follows e (erase (when b h)) v ⇔ ((b ≡ true) × Follows e (erase h) v)
    when-follows true  h v = (λ f → refl , f) , snd
    when-follows false h v = (λ ()) , λ { (() , _) }

    one-follows : (x : Var n) (f : Bool → Bool) (h : Hinted n A) (v : A)
                → Follows e (erase (one x f h)) v ⇔ ((f (look n ρ x) ≡ true) × Follows e (erase h) v)
    one-follows x f h v = read-follows x (λ a → when (f a) h) v then when-follows (f (look n ρ x)) h v

    two-follows : (x y : Var n) (f : Bool → Bool → Bool) (h : Hinted n A) (v : A)
                → Follows e (erase (two x y f h)) v ⇔ ((f (look n ρ x) (look n ρ y) ≡ true) × Follows e (erase h) v)
    two-follows x y f h v = read-follows x (λ a → one y (f a) h) v then one-follows y (f (look n ρ x)) h v

    test-follows : (c : Atom n) (h : Hinted n A) (v : A) → Follows e (erase (test c h)) v ⇔ (Sat n ρ c × Follows e (erase h) v)
    test-follows c h v = passed c then ((λ { (t , f) → fst (passes-⇔ n c ρ) t , f }) , λ { (s , f) → snd (passes-⇔ n c ρ) s , f })
      where
      passed : (c : Atom n) → Follows e (erase (test c h)) v ⇔ ((passes n c ρ ≡ true) × Follows e (erase h) v)
      passed (x is b) = one-follows x (λ a → same a b) h v
      passed (x ≐ y)  = two-follows x y same h v
      passed (x ≢ y)  = two-follows x y (λ a b → flip (same a b)) h v

    tests-follow : (cs : Problem n) (h : Hinted n A) (v : A) → Follows e (erase (tests cs h)) v ⇔ (All n ρ cs × Follows e (erase h) v)
    tests-follow []       h v = (λ f → tt , f) , snd
    tests-follow (c ∷ cs) h v = test-follows c (tests cs h) v then
      ((λ { (s , f) → let a , g = fst (tests-follow cs h v) f in (s , a) , g }) , λ { ((s , a) , g) → s , snd (tests-follow cs h v) (a , g) })

    ways : (p : Program n A) (v : A) → Follows e (tree p) v ⇔ Way n ρ p v
    ways (ret w)      v = self
    ways fail         v = self
    ways (draw x p q) v = subst (λ b → FollowsC (e (key x)) e (tree p) (tree q) v ⇔ WayB n ρ b p q v) (sym (seen x)) (by (e (key x)))
      where
      by : (b : Bool) → FollowsC b e (tree p) (tree q) v ⇔ WayB n ρ b p q v
      by false = ways p v
      by true  = ways q v
    ways (guess x p) v = (λ f → fst (ways p v) (alike (e (key x)) f)) , λ w → unlike (e (key x)) (snd (ways p v) w)
      where
      alike : (b : Bool) → FollowsC b e (tree p) (tree p) v → Follows e (tree p) v
      alike false f = f
      alike true  f = f
      unlike : (b : Bool) → Follows e (tree p) v → FollowsC b e (tree p) (tree p) v
      unlike false f = f
      unlike true  f = f
    ways (given cs p) v = tests-follow cs (body p) v then ((λ { (a , f) → a , fst (ways p v) f }) , λ { (a , w) → a , snd (ways p v) w })
    ways (other x y f p) v = two-follows x y f (body p) v then
      ((λ { (t , g) → t , fst (ways p v) g }) , λ { (t , w) → t , snd (ways p v) w })

  ----------------------------------------------------------------------
  -- The program under decisions made before: its derivations against its ways

  Possible : Decisions → Program n A → A → Set
  Possible δ p v = Σ Assignment λ e → Agrees δ e × Way n (row {A} n key e) p v

  meaning : (δ : Decisions) (p : Program n A) (v : A) → Derivation δ (tree p) v ⇔ Possible δ p v
  meaning δ p v = (λ d → let e , a , f = assign δ (tree p) d in e , a , fst (ways e p v) f)
                , λ { (e , a , w) → derive δ (tree p) e a (snd (ways e p v) w) }

  -- The direction that pruning rests on: a success behind a guard satisfies it.
  satisfies : (δ : Decisions) (cs : Problem n) (p : Program n A) (v : A) → Derivation δ (tree (given cs p)) v
            → Σ Assignment λ e → Agrees δ e × All n (row {A} n key e) cs
  satisfies δ cs p v d = let e , a , c , _ = fst (meaning δ (given cs p) v) d in e , a , c

  ----------------------------------------------------------------------
  -- The hints are justified, and the tree reads nothing but unknowns.

  private
    J = Justified {A} n key
    C = Closed {A} n key

    when-both : (P : Hinted n A → Set) → P fail → (b : Bool) (h : Hinted n A) → P h → P (when b h)
    when-both P f true  h p = p
    when-both P f false h p = f

    one-justified : (x : Var n) (f : Bool → Bool) (h : Hinted n A) → J h → J (one x f h)
    one-justified x f h j = when-both J tt (f false) h j , when-both J tt (f true) h j

    two-justified : (x y : Var n) (f : Bool → Bool → Bool) (h : Hinted n A) → J h → J (two x y f h)
    two-justified x y f h j = one-justified y (f false) h j , one-justified y (f true) h j

    test-justified : (c : Atom n) (h : Hinted n A) → J h → J (test c h)
    test-justified (x is b) = one-justified x λ a → same a b
    test-justified (x ≐ y)  = two-justified x y same
    test-justified (x ≢ y)  = two-justified x y λ a b → flip (same a b)

    tests-justified : (cs : Problem n) (h : Hinted n A) → J h → J (tests cs h)
    tests-justified []       h j = j
    tests-justified (c ∷ cs) h j = test-justified c (tests cs h) (tests-justified cs h j)

    at : (x : Var n) (l r : Hinted n A) → C l → C r → C (choice (key x) l r)
    at x l r cl cr = (x , refl) , (cl , cr)

    one-closed : (x : Var n) (f : Bool → Bool) (h : Hinted n A) → C h → C (one x f h)
    one-closed x f h c = at x (when (f false) h) (when (f true) h) (when-both C tt (f false) h c) (when-both C tt (f true) h c)

    two-closed : (x y : Var n) (f : Bool → Bool → Bool) (h : Hinted n A) → C h → C (two x y f h)
    two-closed x y f h c = at x (one y (f false) h) (one y (f true) h) (one-closed y (f false) h c) (one-closed y (f true) h c)

    test-closed : (c : Atom n) (h : Hinted n A) → C h → C (test c h)
    test-closed (x is b) = one-closed x λ a → same a b
    test-closed (x ≐ y)  = two-closed x y same
    test-closed (x ≢ y)  = two-closed x y λ a b → flip (same a b)

    tests-closed : (cs : Problem n) (h : Hinted n A) → C h → C (tests cs h)
    tests-closed []       h c = c
    tests-closed (a ∷ cs) h c = test-closed a (tests cs h) (tests-closed cs h c)

  justified      : (p : Program n A) → Justified n key (hinted p)
  justified-body : (p : Program n A) → Justified n key (body p)
  justified p = (λ e v f → certain-holds n (row {A} n key e) p v (fst (ways e p v) f)) , justified-body p
  justified-body (ret _)         = tt
  justified-body fail            = tt
  justified-body (draw x p q)    = justified p , justified q
  justified-body (guess x p)     = justified-body p , justified-body p
  justified-body (given cs p)    = tests-justified cs (body p) (justified-body p)
  justified-body (other x y f p) = two-justified x y f (body p) (justified-body p)

  closed      : (p : Program n A) → Closed n key (hinted p)
  closed-body : (p : Program n A) → Closed n key (body p)
  closed p = closed-body p
  closed-body (ret _)         = tt
  closed-body fail            = tt
  closed-body (draw x p q)    = at x (hinted p) (hinted q) (closed p) (closed q)
  closed-body (guess x p)     = at x (body p) (body p) (closed-body p) (closed-body p)
  closed-body (given cs p)    = tests-closed cs (body p) (closed-body p)
  closed-body (other x y f p) = two-closed x y f (body p) (closed-body p)

------------------------------------------------------------------------
-- For every program, budget and fuel: the pruned search with its report settled is the
-- reference. Nothing is asked of the keys, so two unknowns may share one.

pruned : {A : Set} (n : Nat) (key : Var n → ID) (k m : Nat) → Program n A → Report n A
pruned n key k m p = begin n key k m (hinted key p)

pruned-outcome : {A : Set} (n : Nat) (key : Var n → ID) (k m : Nat) (p : Program n A)
               → finish n key k (pruned n key k m p) ≡ search m [] (tree key p)
pruned-outcome n key k m p = same-outcome n key k m (hinted key p) (justified key p) (closed key p)
