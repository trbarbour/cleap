{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32P, the theorems, for any four members that each show finitely many things, and then
-- for CA27F's blocks.
--
-- * The number that a ledger has for a question that isn't worth a solve is its answer. So the
--   pairs and triples are complete before the four are asked for, and none is paid again.
-- * After the way out the number of the union is still between the limits.
-- * With an allowance for the four together, and ten more solves, the limits always meet. So they
--   are the number.
-- * If the limits met before, everything is given back.

module CA32P.Right where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Bag using (Discrete ; subst ; sym ; trans ; cong)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; Means ; tested ; smaller ; smaller-greatest ; reflexive ; +-zero ; +-suc)
open import CA13H.Language using (Val ; Var ; _⇔_)
open import CA15C.Finite using (size ; val-discrete)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA28P.Lists using (Listing)
open import CA29D.Exact using (listing-as) renaming (module General to Pairs)
open import CA29D.Forest using (Family ; at)
import CA29D.OfBlocks as D
open import CA30E.Grow using (each ; same)
open import CA30R.Ledger
open import CA30R.Right using (module Enclosed)
open import CA30R.Spend using (Question ; pair ; triple ; open-question ; module Solve)
open import CA31D.Right using () renaming (module Tight to Two)
open import CA31E.Once using (Has ; NoneLike ; has-still ; not-again)
open import CA31E.Resume using (meets ; unasked ; is-third ; answered ; _or_ ; _and-not_)
open import CA31E.Splits using (sum)
open import CA31F.Right using (module Kept)
open import CA31R.Client using (narrower)
open import CA31R.Splits
open import CA31R.Tight using (Step ; bounds ; asked-in ; one-each ; module Tight)
open import CA32P.Escape
open import CA32P.Four renaming (module General to Numbers)

private variable
  n : Nat

------------------------------------------------------------------------

private
  larger-least : (a b z : Nat) → a ≤ z → b ≤ z → larger a b ≤ z
  larger-least a b z p q = by (a ≤ᵇ b)
    where
    by : (d : Bool) → choose d b a ≤ z
    by true  = q
    by false = p

  larger-fits : (a b : Nat) → (a ≤ larger a b) × (b ≤ larger a b)
  larger-fits a b = by (a ≤ᵇ b) (tested a b)
    where
    above : (b : Nat) → b ≤ suc b
    above zero    = tt
    above (suc b) = above b
    by : (d : Bool) → Means a b d → (a ≤ choose d b a) × (b ≤ choose d b a)
    by true  p = p , ≤-refl b
    by false p = ≤-refl a , ≤-trans b (suc b) a (above b) p

  both-ways : (a b : Nat) → a ≤ b → b ≤ a → a ≡ b
  both-ways zero    zero    _ _ = refl
  both-ways zero    (suc b) _ ()
  both-ways (suc a) zero    () _
  both-ways (suc a) (suc b) p q = cong suc (both-ways a b p q)

  not-less : (a b : Nat) → (a < b) ≡ false → b ≤ a
  not-less a       zero    e = tt
  not-less zero    (suc b) ()
  not-less (suc a) (suc b) e = not-less a b e

  same-names : (a b : Var n) → same a b ≡ true → a ≡ b
  same-names {suc n} (inl _) (inl _) e = refl
  same-names {suc n} (inl _) (inr _) ()
  same-names {suc n} (inr _) (inl _) ()
  same-names {suc n} (inr a) (inr b) e = cong inr (same-names a b e)

  not-worth : (b c : Bool) → (b and-not c) ≡ false → (b ≡ false) ⊎ (c ≡ true)
  not-worth true  true  _ = inr refl
  not-worth true  false ()
  not-worth false c     _ = inl refl

  either-one : (b c : Bool) → (b or c) ≡ true → (b ≡ true) ⊎ (c ≡ true)
  either-one true  c _ = inl refl
  either-one false c e = inr e

  taken-back : (u m k : Nat) → u + m ≡ k → (k - m) ≡ u
  taken-back u zero    k       e = trans (sym e) (+-zero u)
  taken-back u (suc m) zero    e = ⊥-elim (no (trans (sym (+-suc u m)) e))
    where
    no : {a : Nat} → suc a ≡ 0 → ⊥
    no ()
  taken-back u (suc m) (suc k) e = taken-back u m k (down (trans (sym (+-suc u m)) e))
    where
    down : {a b : Nat} → suc a ≡ suc b → a ≡ b
    down = cong λ { zero → zero ; (suc a) → a }

  if-meets : (k : Limits) → meets k ≡ true → highest k ≤ lowest k
  if-meets k e = subst (Means (highest k) (lowest k)) e (tested (highest k) (lowest k))

------------------------------------------------------------------------

module Finish {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
              (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
              (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Two d Shows listed meet meet-exact number number-right using (Sound ; Above ; fresh-sound ; solved-sound ; two-enclosed)
  open Pairs d Shows listed meet meet-exact number number-right using (Some)
  open Enclosed d Shows listed meet meet-exact number number-right using (Right ; certain-right)
  open Kept d Shows listed meet meet-exact number number-right using (fewer)
  open Numbers d Shows listed meet meet-exact number number-right using (same-number ; four)

  Inside : Limits → Nat → Set
  Inside k u = (lowest k ≤ u) × (u ≤ highest k)

  private
    into : (x y : X) (v : A) → Shows x v → Shows y v → Shows (meet x y) v
    into x y v p q = snd (meet-exact x y v) (p , q)

    out : (x y : X) (v : A) → Shows (meet x y) v → Shows x v × Shows y v
    out x y v = fst (meet-exact x y v)

    first-turned : (x y z : X) → number (meet (meet x y) z) ≡ number (meet (meet y x) z)
    first-turned x y z = same-number (meet (meet x y) z) (meet (meet y x) z) λ v → turn x y v , turn y x v
      where
      turn : (x y : X) (v : A) → Shows (meet (meet x y) z) v → Shows (meet (meet y x) z) v
      turn x y v s = let s′ , r = out (meet x y) z v s ; p , q = out x y v s′ in into (meet y x) z v (into y x v q p) r

    last-turned : (x y z : X) → number (meet (meet x y) z) ≡ number (meet (meet x z) y)
    last-turned x y z = same-number (meet (meet x y) z) (meet (meet x z) y) λ v → turn y z v , turn z y v
      where
      turn : (y z : X) (v : A) → Shows (meet (meet x y) z) v → Shows (meet (meet x z) y) v
      turn y z v s = let s′ , r = out (meet x y) z v s ; p , q = out x y v s′ in into (meet x z) y v (into x z v p r) q

  ----------------------------------------------------------------------
  -- 1. The number in the ledger, for any number of members

  module _ {n : Nat} (xs : Family X n) where
    private
      N = each number xs
      asked = answer meet number xs

      of : Order n → Nat
      of (a , b , c) = asked (triple a b c)

      -- A stored triple is not below its number, in the order in which it is stored.
      enough : (t : Ledger n) (b c a : Var n) (ts : List (Var n × Nat)) → Above xs b c ts → is-third a ts ≡ true → of (a , b , c) ≤ found-third a ts
      enough t b c a []             h ()
      enough t b c a ((e , v) ∷ ts) (l , h) = by (same a e) refl
        where
        by : (d : Bool) → same a e ≡ d → (d or is-third a ts) ≡ true → of (a , b , c) ≤ choose d v (found-third a ts)
        by true  q _ = subst (λ e → of (e , b , c) ≤ v) (sym (same-names a e q)) l
        by false q m = enough t b c a ts h m

      is-stored : Ledger n → Order n → Bool
      is-stored t (a , b , c) = is-third a (thirds (look t b c))

      any-stored : Ledger n → Order n → List (Order n) → Bool
      any-stored t o []        = is-stored t o
      any-stored t o (o′ ∷ os) = is-stored t o or any-stored t o′ os

      All-are : Nat → Order n → List (Order n) → Set
      All-are w o []        = of o ≡ w
      All-are w o (o′ ∷ os) = (of o ≡ w) × All-are w o′ os

      module _ (t : Ledger n) (s : Sound xs t) (w : Nat) where

        one-below : (o : Order n) → of o ≡ w → found t o ≤ w
        one-below (a , b , c) e = subst (found t (a , b , c) ≤_) e
          (≤-trans (found t (a , b , c)) (certain N t a b c) (of (a , b , c)) (fst (larger-fits (found t (a , b , c)) _)) (certain-right xs t (fst s) a b c))

        one-above : (o : Order n) → of o ≡ w → is-stored t o ≡ true → w ≤ found t o
        one-above (a , b , c) e m = subst (_≤ found t (a , b , c)) e (enough t b c a (thirds (look t b c)) (snd s b c) m)

        most-below : (o : Order n) (os : List (Order n)) → All-are w o os → most-found t o os ≤ w
        most-below o []        e        = one-below o e
        most-below o (o′ ∷ os) (e , es) = larger-least (found t o) (most-found t o′ os) w (one-below o e) (most-below o′ os es)

        most-above : (o : Order n) (os : List (Order n)) → All-are w o os → any-stored t o os ≡ true → w ≤ most-found t o os
        most-above o []        e        m = one-above o e m
        most-above o (o′ ∷ os) (e , es) m = by (either-one (is-stored t o) (any-stored t o′ os) m)
          where
          by : _ → w ≤ larger (found t o) (most-found t o′ os)
          by (inl m) = ≤-trans w (found t o) (larger (found t o) (most-found t o′ os)) (one-above o e m) (fst (larger-fits (found t o) (most-found t o′ os)))
          by (inr m) = ≤-trans w (most-found t o′ os) (larger (found t o) (most-found t o′ os)) (most-above o′ os es m) (snd (larger-fits (found t o) (most-found t o′ os)))

    known-right : (t : Ledger n) (q : Question n) → Sound xs t → unasked N t q ≡ false → known N t q ≡ asked q
    known-right t (pair a b) (r , _) u = both-ways (low c) (asked (pair a b)) (fst (r a b)) (≤-trans (asked (pair a b)) (high c) (low c) (fst (snd (r a b))) (by (not-worth (open-question N t (pair a b)) false u)))
      where
      c = look t a b
      by : _ → high c ≤ low c
      by (inl e) = not-less (low c) (high c) e
      by (inr ())
    known-right t (triple a b c) s@(r , _) u = both-ways K W
        (larger-least (certain N t a b c) M W (certain-right xs t r a b c) (most-below t s W (a , b , c) (other-orders a b c) alike))
        (by (not-worth (open-question N t (triple a b c)) (answered t (triple a b c)) u))
      where
      x = at xs a
      y = at xs b
      z = at xs c
      W = asked (triple a b c)
      M = most-found t (a , b , c) (other-orders a b c)
      K = larger (certain N t a b c) M
      -- The number is the same in all six orders.
      bac = first-turned y x z
      bca = trans (last-turned y z x) bac
      cab = trans (first-turned z x y) (last-turned x z y)
      alike : All-are W (a , b , c) (other-orders a b c)
      alike = refl , last-turned x z y , bac , bca , cab , trans (first-turned z y x) bca
      I J H : Nat
      H = high (look t a b)
      I = high (look t b c)
      J = high (look t a c)
      in-pair : (e f : Var n) → ((v : A) → Shows (meet (meet x y) z) v → Shows (meet (at xs e) (at xs f)) v) → W ≤ high (look t e f)
      in-pair e f h = ≤-trans W (asked (pair e f)) (high (look t e f)) (fewer (meet (meet x y) z) (meet (at xs e) (at xs f)) h) (fst (snd (r e f)))
      most : W ≤ smaller H (smaller I J)
      most = smaller-greatest H (smaller I J) W (in-pair a b λ v s → fst (out (meet x y) z v s))
        (smaller-greatest I J W (in-pair b c λ v s → let s′ , q = out (meet x y) z v s in into y z v (snd (out x y v s′)) q)
                                (in-pair a c λ v s → let s′ , q = out (meet x y) z v s in into x z v (fst (out x y v s′)) q))
      by : _ → W ≤ K
      by (inl e) = ≤-trans W (certain N t a b c) K (≤-trans W (smaller H (smaller I J)) (certain N t a b c) most (not-less (certain N t a b c) (smaller H (smaller I J)) e))
                     (fst (larger-fits (certain N t a b c) M))
      by (inr m) = ≤-trans W M K (most-above t s W (a , b , c) (other-orders a b c) alike m) (snd (larger-fits (certain N t a b c) M))

    ------------------------------------------------------------------
    -- 2. A list of questions, with as much as is allowed

    open Count meet number xs N

    answers-of : List (Question n) → List Nat
    answers-of []       = []
    answers-of (q ∷ qs) = asked q ∷ answers-of qs

    Fine : List (Question n) → Counted n → Set
    Fine qs (full vs t _) = (vs ≡ answers-of qs) × Sound xs t
    Fine qs (short t)     = Sound xs t

    private
      stored-is : (t : Ledger n) (q : Question n) → stored t q (asked q) ≡ Solve.solved meet number xs N t q
      stored-is t (pair _ _)     = refl
      stored-is t (triple _ _ _) = refl

      with-fine : (q : Question n) (qs : List (Question n)) (v : Nat) (c : Counted n) → v ≡ asked q → Fine qs c → Fine (q ∷ qs) (with-number v c)
      with-fine q qs v (full vs t left) e (f , s) = two e f , s
        where
        two : {v w : Nat} {vs ws : List Nat} → v ≡ w → vs ≡ ws → (v ∷ vs) ≡ (w ∷ ws)
        two refl refl = refl
      with-fine q qs v (short t)        e s       = s

    mutual

      count-fine : (qs : List (Question n)) (t : Ledger n) (left : Nat) → Sound xs t → Fine qs (count qs t left)
      count-fine []       t left s = refl , s
      count-fine (q ∷ qs) t left s = count-if-fine q qs t left s (unasked N t q) refl

      count-if-fine : (q : Question n) (qs : List (Question n)) (t : Ledger n) (left : Nat) → Sound xs t → (b : Bool) → unasked N t q ≡ b → Fine (q ∷ qs) (count-if q qs t left b)
      count-if-fine q qs t left       s false u = with-fine q qs (known N t q) (count qs t left) (known-right t q s u) (count-fine qs t left s)
      count-if-fine q qs t zero       s true  u = s
      count-if-fine q qs t (suc left) s true  u = with-fine q qs (asked q) (count qs (stored t q (asked q)) left) refl
        (count-fine qs (stored t q (asked q)) left (subst (Sound xs) (sym (stored-is t q)) (solved-sound xs t q s)))

    -- With one solve for each question the list is completed, and what is more is left.
    Leaves : Nat → Counted n → Set
    Leaves r (full _ _ left) = r ≤ left
    Leaves r (short _)       = ⊥

    private
      with-leaves : (r v : Nat) (c : Counted n) → Leaves r c → Leaves r (with-number v c)
      with-leaves r v (full _ _ _) l = l
      with-leaves r v (short _)    ()

      one-less : (a b : Nat) → suc a ≤ b → a ≤ b
      one-less zero    b       _ = tt
      one-less (suc a) zero    ()
      one-less (suc a) (suc b) p = one-less a b p

    count-leaves : (qs : List (Question n)) (t : Ledger n) (r left : Nat) → size qs + r ≤ left → Leaves r (count qs t left)
    count-leaves []       t r left l = l
    count-leaves (q ∷ qs) t r left l = by left (unasked N t q) l
      where
      by : (left : Nat) (b : Bool) → suc (size qs + r) ≤ left → Leaves r (count-if q qs t left b)
      by left       false l = with-leaves r (known N t q) (count qs t left) (count-leaves qs t r left (one-less (size qs + r) left l))
      by zero       true  ()
      by (suc left) true  l = with-leaves r (asked q) (count qs (stored t q (asked q)) left) (count-leaves qs (stored t q (asked q)) r left l)

    ------------------------------------------------------------------
    -- 3. What is paid, and that nothing known is paid again

    mutual

      count-bill : List (Question n) → Ledger n → Nat → List (Question n)
      count-bill []       t left = []
      count-bill (q ∷ qs) t left = bill-if q qs t left (unasked N t q)

      bill-if : Question n → List (Question n) → Ledger n → Nat → Bool → List (Question n)
      bill-if q qs t left       false = count-bill qs t left
      bill-if q qs t zero       true  = []
      bill-if q qs t (suc left) true  = q ∷ count-bill qs (Solve.solved meet number xs N t q) left

    AllHave : Ledger n → List (Question n) → Set
    AllHave t []       = ⊤
    AllHave t (p ∷ ps) = Has t p × AllHave t ps

    NoneOf : List (Question n) → List (Question n) → Set
    NoneOf ps []       = ⊤
    NoneOf ps (q ∷ qs) = NoneLike q ps × NoneOf ps qs

    private
      all-still : (t : Ledger n) (q : Question n) (ps : List (Question n)) → AllHave t ps → AllHave (Solve.solved meet number xs N t q) ps
      all-still t q []       h        = tt
      all-still t q (p ∷ ps) (h , hs) = has-still meet number xs N t q p h , all-still t q ps hs

      none-like : (t : Ledger n) (q : Question n) (ps : List (Question n)) → unasked N t q ≡ true → AllHave t ps → NoneLike q ps
      none-like t q []       u h        = tt
      none-like t q (p ∷ ps) u (h , hs) = not-again meet number xs N t q p u h , none-like t q ps u hs

    mutual

      known-not-paid : (ps qs : List (Question n)) (t : Ledger n) (left : Nat) → AllHave t ps → NoneOf ps (count-bill qs t left)
      known-not-paid ps []       t left h = tt
      known-not-paid ps (q ∷ qs) t left h = not-paid-if ps q qs t left h (unasked N t q) refl

      not-paid-if : (ps : List (Question n)) (q : Question n) (qs : List (Question n)) (t : Ledger n) (left : Nat) → AllHave t ps → (b : Bool) → unasked N t q ≡ b →
                    NoneOf ps (bill-if q qs t left b)
      not-paid-if ps q qs t left       h false u = known-not-paid ps qs t left h
      not-paid-if ps q qs t zero       h true  u = tt
      not-paid-if ps q qs t (suc left) h true  u = none-like t q ps u h , known-not-paid ps qs (Solve.solved meet number xs N t q) left (all-still t q ps h)

  ----------------------------------------------------------------------
  -- 4. Four members

  module _ (xs : Family X 4) (us : List A) (U : Listing d (Some xs) us) where
    private
      N = each number xs
      ps = answers-of xs six-pairs
      ts = answers-of xs four-triples
      F = all-four meet number xs
      a = at xs p₁
      b = at xs p₂
      c = at xs p₃
      e = at xs p₄

    open Attempt meet number xs N

    -- union + (pairs + four) = singles + triples
    all-numbers : size us + (total ps + F) ≡ singles + total ts
    all-numbers = four a b c e us (listing-as d us (λ v → (λ { (inl (inl (inl (inr p)))) → inl (inl (inl p)) ; (inl (inl (inr p))) → inl (inl (inr p)) ; (inl (inr p)) → inl (inr p) ; (inr p) → inr p
                                                             ; (inl (inl (inl (inl ())))) })
                                                          , λ { (inl (inl (inl p))) → inl (inl (inl (inr p))) ; (inl (inl (inr p))) → inl (inl (inr p)) ; (inl (inr p)) → inl (inr p) ; (inr p) → inr p }) U)

    -- If a triple is empty, so are the four together.
    empty-triple : some-zero ts ≡ true → F ≡ 0
    empty-triple = by (asked₁) (asked₂) (asked₃) (asked₄) refl refl refl refl
      where
      asked₁ = number (meet (meet a b) c)
      asked₂ = number (meet (meet a b) e)
      asked₃ = number (meet (meet a c) e)
      asked₄ = number (meet (meet b c) e)
      w = meet (meet (meet a b) c) e
      nothing-in : (x : X) → ((v : A) → Shows w v → Shows x v) → number x ≡ 0 → F ≡ 0
      nothing-in x h q = none F (subst (F ≤_) q (fewer w x h))
        where
        none : (k : Nat) → k ≤ 0 → k ≡ 0
        none zero    _ = refl
        none (suc _) ()
      all : (v : A) → Shows w v → (Shows a v × Shows b v) × (Shows c v × Shows e v)
      all v s = let s′ , r = out (meet (meet a b) c) e v s ; s″ , q = out (meet a b) c v s′ in out a b v s″ , q , r
      by : (k l m o : Nat) → asked₁ ≡ k → asked₂ ≡ l → asked₃ ≡ m → asked₄ ≡ o → some-zero (k ∷ l ∷ m ∷ o ∷ []) ≡ true → F ≡ 0
      by zero    l m o p _ _ _ _ = nothing-in (meet (meet a b) c) (λ v s → fst (out (meet (meet a b) c) e v s)) p
      by (suc _) zero m o _ p _ _ _ = nothing-in (meet (meet a b) e) (λ v s → let (x , y) , _ , q = all v s in into (meet a b) e v (into a b v x y) q) p
      by (suc _) (suc _) zero o _ _ p _ _ = nothing-in (meet (meet a c) e) (λ v s → let (x , _) , z , q = all v s in into (meet a c) e v (into a c v x z) q) p
      by (suc _) (suc _) (suc _) zero _ _ _ p _ = nothing-in (meet (meet b c) e) (λ v s → let (_ , y) , z , q = all v s in into (meet b c) e v (into b c v y z) q) p
      by (suc _) (suc _) (suc _) (suc _) _ _ _ _ ()

    Good : Outcome 4 → Set
    Good o = Sound xs (reached o) × Inside (around o) (size us)

    private
      narrower-inside : (t : Ledger 4) (k : Limits) → Sound xs t → Inside k (size us) → Inside (narrower k (bounds N t)) (size us)
      narrower-inside t k s (l , h) = larger-least (lowest k) (lowest k′) (size us) l (fst i) , smaller-greatest (highest k) (highest k′) (size us) h (snd i)
        where
        k′ = bounds N t
        i = two-enclosed xs t s (planned t) us U

      exactly-inside : (u : Nat) → u ≡ size us → Inside (exactly u) (size us)
      exactly-inside u p = reflexive p , reflexive (sym p)

      decide-good : (t : Ledger 4) (k : Limits) (left s : Nat) → Sound xs t → Inside k (size us) → (z m : Bool) → some-zero ts ≡ z → Good (decide t k left s (total ps) (total ts) z m)
      decide-good t k left s h i z     true  _ = h , i
      decide-good t k left s h i true  false q = h , exactly-inside _ (taken-back (size us) (total ps) (singles + total ts)
        (trans (cong (size us +_) (trans (sym (+-zero (total ps))) (cong (total ps +_) (sym (empty-triple q))))) all-numbers))
      decide-good t k left s h i false false _ = h , exactly-inside _ (taken-back (size us) (total ps + F) (singles + total ts) all-numbers)

      after-triples-good : (k : Limits) (s : Nat) (c : Counted 4) → Inside k (size us) → Fine xs four-triples c → Good (after-triples k s (total ps) c)
      after-triples-good k s (short t)         i h        = h , narrower-inside t k h i
      after-triples-good k s (full ._ t left) i (refl , h) = decide-good t k′ left s h (narrower-inside t k h i) (some-zero ts) (meets k′) refl
        where k′ = narrower k (bounds N t)

      after-pairs-good : (k : Limits) (s : Nat) (c : Counted 4) → Inside k (size us) → Fine xs six-pairs c → Good (after-pairs k s c)
      after-pairs-good k s (short t)         i h        = h , narrower-inside t k h i
      after-pairs-good k s (full ._ t left) i (refl , h) = after-triples-good k s (count four-triples t left) i (count-fine xs four-triples t left h)
        where open Count meet number xs N using (count)

    -- Whatever is allowed, the ledger stays sound, and the number is between the limits.
    attempt-good : (t : Ledger 4) (k : Limits) (left spare : Nat) → Sound xs t → Inside k (size us) → Good (attempt t k left spare)
    attempt-good t k left zero    h i = h , i
    attempt-good t k left (suc s) h i = by (meets k)
      where
      open Count meet number xs N using (count)
      by : (b : Bool) → Good (choose b (outcome t k left (suc s)) (after-pairs k s (count six-pairs t left)))
      by true  = h , i
      by false = after-pairs-good k s (count six-pairs t left) i (count-fine xs six-pairs t left h)

    ------------------------------------------------------------------
    -- 5. Ten solves and one question for the four are always enough.

    Settled : Outcome 4 → Set
    Settled o = highest (around o) ≤ lowest (around o)

    -- What is left of the questions for the four: all, or one less, and then the limits meet
    Spared : Nat → Outcome 4 → Set
    Spared s o = (spare o ≡ suc s) ⊎ ((spare o ≡ s) × Settled o)

    private
      decide-settled : (t : Ledger 4) (k : Limits) (left s ps ts : Nat) (z m : Bool) → meets k ≡ m → Settled (decide t k left s ps ts z m)
      decide-settled t k left s ps ts z     true  e = if-meets k e
      decide-settled t k left s ps ts true  false _ = ≤-refl ((singles + ts) - ps)
      decide-settled t k left s ps ts false false _ = ≤-refl ((singles + ts) - (ps + F))

      after-triples-settled : (k : Limits) (s ps : Nat) (c : Counted 4) → Leaves xs 0 c → Settled (after-triples k s ps c)
      after-triples-settled k s ps (full ts t left) _ = decide-settled t k′ left s ps (total ts) (some-zero ts) (meets k′) refl
        where k′ = narrower k (bounds N t)
      after-triples-settled k s ps (short _)        ()

      after-pairs-settled : (k : Limits) (s : Nat) (c : Counted 4) → Leaves xs 4 c → Settled (after-pairs k s c)
      after-pairs-settled k s (full ps t left) l = after-triples-settled k s (total ps) (count four-triples t left) (count-leaves xs four-triples t 0 left l)
        where open Count meet number xs N using (count)
      after-pairs-settled k s (short _)        ()

      decide-spared : (t : Ledger 4) (k : Limits) (left s ps ts : Nat) (z m : Bool) → Spared s (decide t k left s ps ts z m)
      decide-spared t k left s ps ts z     true  = inl refl
      decide-spared t k left s ps ts true  false = inl refl
      decide-spared t k left s ps ts false false = inr (refl , ≤-refl ((singles + ts) - (ps + F)))

      after-triples-spared : (k : Limits) (s ps : Nat) (c : Counted 4) → Spared s (after-triples k s ps c)
      after-triples-spared k s ps (full ts t left) = decide-spared t (narrower k (bounds N t)) left s ps (total ts) (some-zero ts) (meets (narrower k (bounds N t)))
      after-triples-spared k s ps (short _)        = inl refl

      after-pairs-spared : (k : Limits) (s : Nat) (c : Counted 4) → Spared s (after-pairs k s c)
      after-pairs-spared k s (full ps t left) = after-triples-spared k s (total ps) (count four-triples t left)
        where open Count meet number xs N using (count)
      after-pairs-spared k s (short _)        = inl refl

    ten-and-one : (t : Ledger 4) (k : Limits) (left s : Nat) → 10 ≤ left → Settled (attempt t k left (suc s))
    ten-and-one t k left s l = by (meets k) refl
      where
      open Count meet number xs N using (count)
      by : (b : Bool) → meets k ≡ b → Settled (choose b (outcome t k left (suc s)) (after-pairs k s (count six-pairs t left)))
      by true  e = if-meets k e
      by false _ = after-pairs-settled k s (count six-pairs t left) (count-leaves xs six-pairs t 4 left l)

    -- At most one question for the four is used up, and only if it gives the number.
    one-at-most : (t : Ledger 4) (k : Limits) (left s : Nat) → Spared s (attempt t k left (suc s))
    one-at-most t k left s = by (meets k)
      where
      open Count meet number xs N using (count)
      by : (b : Bool) → Spared s (choose b (outcome t k left (suc s)) (after-pairs k s (count six-pairs t left)))
      by true  = inl refl
      by false = after-pairs-spared k s (count six-pairs t left)

    -- If the limits met before, nothing is used up.
    all-given-back : (t : Ledger 4) (k : Limits) (left spare : Nat) → meets k ≡ true → attempt t k left spare ≡ outcome t k left spare
    all-given-back t k left zero    e = refl
    all-given-back t k left (suc s) e = cong (λ b → choose b (outcome t k left (suc s)) (after-pairs k s (count six-pairs t left))) e
      where open Count meet number xs N using (count)

    ------------------------------------------------------------------
    -- 6. After CA31R's client, whatever its parts were

    module _ (steps : List Step) (period : Maybe Nat) where
      private
        module T = Tight meet number xs N steps period

        Held : Ledger 4 → Limits → Set
        Held t k = Sound xs t × Inside k (size us)

        open Keeps (unasked N) (bounds N) (asked-in N) (one-each N) period Held (λ t k (h , i) → h , narrower-inside t k h i)

        client-held : (parts : List Nat) → Holds (fst (T.add-all parts (T.start , 0)))
        client-held parts = subst (λ v → Holds (fst v)) (sym (parts-don't-matter (unasked N) (bounds N) (asked-in N) (one-each N) period (Solve.solved meet number xs N) parts T.start))
          (resume-keeps (Solve.solved meet number xs N) (λ t k q _ (h , i) → solved-sound xs t q h , i) (sum parts) T.start
            (next-keeps steps (fresh N) (bounds N (fresh N)) (fresh-sound xs , two-enclosed xs (fresh N) (fresh-sound xs) (planned (fresh N)) us U)))

      after : List Nat → Nat → Nat → Outcome 4
      after parts more spare = Opened.after-parts meet number steps period parts more spare xs

      after-good : (parts : List Nat) (more spare : Nat) → Good (after parts more spare)
      after-good parts more spare = attempt-good (T.ledger-of w) (T.best w) (rest + more) spare (fst held) (snd held)
        where
        w = fst (T.add-all parts (T.start , 0))
        rest = snd (T.add-all parts (T.start , 0))
        held = client-held parts

      -- With ten solves more the number is known.
      after-exact : (parts : List Nat) (more s : Nat) → 10 ≤ more → let k = around (after parts more (suc s)) in (lowest k ≡ size us) × (highest k ≡ size us)
      after-exact parts more s l = both-ways (lowest k) (size us) p (≤-trans (size us) (highest k) (lowest k) q m)
                                 , both-ways (highest k) (size us) (≤-trans (highest k) (lowest k) (size us) m p) q
        where
        w = fst (T.add-all parts (T.start , 0))
        rest = snd (T.add-all parts (T.start , 0))
        k = around (after parts more (suc s))
        p = fst (snd (after-good parts more (suc s)))
        q = snd (snd (after-good parts more (suc s)))
        above : (a b : Nat) → b ≤ a + b
        above zero    b = ≤-refl b
        above (suc a) b = ≤-trans b (a + b) (suc (a + b)) (above a b) (next (a + b))
          where
          next : (b : Nat) → b ≤ suc b
          next zero    = tt
          next (suc b) = next b
        m = ten-and-one (T.ledger-of w) (T.best w) (rest + more) s (≤-trans 10 more (rest + more) l (above rest more))

------------------------------------------------------------------------
-- 7. CA27F's blocks

module OfBlocks {j : Nat} = Finish (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right

module _ {j : Nat} (as : Family (Block j) 4) (us : List (Val j)) (U : Lists (D.Some as) us) (steps : List Step) (period : Maybe Nat) (parts : List Nat) (more : Nat) where

  union-around : (spare : Nat) → let k = around (Blocks.after-parts steps period parts more spare as) in (lowest k ≤ size us) × (size us ≤ highest k)
  union-around spare = snd (OfBlocks.after-good as us U steps period parts more spare)

  union-exact : (s : Nat) → 10 ≤ more → let k = around (Blocks.after-parts steps period parts more (suc s) as) in (lowest k ≡ size us) × (highest k ≡ size us)
  union-exact s = OfBlocks.after-exact as us U steps period parts more s
