{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37E, a count by rows. For any family of members that each show finitely many things, and with `times` for how many members show one:
--
--   the single members, all triples, and for each thing the fours among one member less than show it
--     =  the union, all pairs and all fours                                                        (`excess`).
--
-- So singles - pairs + triples - fours falls short of the union by exactly that: a thing in m members is missed once for each choice of 4 from
-- m - 1. It follows that
--
-- * a thing in five members makes the sum too small, by at least the number of things in these five (`five-below`);
-- * for exactly five members the sum falls short by exactly the number of things in all of them (`five-exact`);
-- * if nothing is in all of these five, for each choice of five members, the sum is the union (`all-empty`).
module CA37E.Rows where

open import Kics.Base
open import Kics.Bag using (Discrete ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (# ; _⊕_ ; arrange ; +-mono ; +-comm ; +-zero ; reflexive)
open import CA13H.Language using (Var ; _⇔_)
open import CA15C.Finite using (Once ; size ; inl≢inr ; inr-same)
open import CA28P.Lists using (Listing)
open import CA29D.Exact using (member? ; one-more) renaming (module General to Pairs)
open import CA29D.Forest using (Family ; at ; module Sums)
open import CA30E.Grow using (each ; everyone)
open import CA33D.Fourth using () renaming (module General to Fourth)
open import CA34H.Cliques using (names)
open import CA34H.Right using (sum-over)
open import CA35D.Right using (Picked ; All-in)
open import CA36E.Fifth using () renaming (module General to Fifth)
open import CA36E.Members using () renaming (module General to Members)
open import CA36E.Quads using (Four ; four ; Five ; five)

private variable
  A B : Set
  m n : Nat

------------------------------------------------------------------------
-- 1. Numbers

-- How many choices of k there are among m
among : (m k : Nat) → Nat
among m       zero    = 1
among zero    (suc k) = 0
among (suc m) (suc k) = among m k + among m (suc k)

one-less : Nat → Nat
one-less zero    = 0
one-less (suc m) = m

-- What the sum misses for a thing that is in so many members
beyond : Nat → Nat
beyond t = among (one-less t) 4

private
  both : {a b c e : Nat} → a ≡ b → c ≡ e → a + c ≡ b + e
  both refl refl = refl

  among-one : (m : Nat) → among m 1 ≡ m
  among-one zero    = refl
  among-one (suc m) = cong suc (among-one m)

  -- One thing in suc p members, on both sides
  one-thing : (p : Nat) → (suc p + among (suc p) 3) + beyond (suc p) ≡ (1 + among (suc p) 2) + among (suc p) 4
  one-thing p = trans (arrange (1 ∷ p ∷ among p 2 ∷ among p 3 ∷ among p 4 ∷ []) (((# 0 ⊕ # 1) ⊕ (# 2 ⊕ # 3)) ⊕ # 4) ((# 0 ⊕ (# 1 ⊕ # 2)) ⊕ (# 3 ⊕ # 4)) refl)
    (cong (λ q → (1 + (q + among p 2)) + among (suc p) 4) (sym (among-one p)))

  first-part : (a b : Nat) → a ≤ a + b
  first-part zero    b = tt
  first-part (suc a) b = first-part a b

  four-of : (r : Nat) → 1 ≤ among (4 + r) 4
  four-of r = ≤-trans 1 (among (3 + r) 3) (among (4 + r) 4) (≤-trans 1 (among (2 + r) 2) (among (3 + r) 3) (≤-trans 1 (among (1 + r) 1) (among (2 + r) 2) (first-part 1 (among r 1))
    (first-part (among (1 + r) 1) (among (1 + r) 2))) (first-part (among (2 + r) 2) (among (2 + r) 3))) (first-part (among (3 + r) 3) (among (3 + r) 4))

  missed-once : (t : Nat) → 5 ≤ t → 1 ≤ beyond t
  missed-once (suc (suc (suc (suc (suc r))))) _ = four-of r
  missed-once zero                       ()
  missed-once (suc zero)                 ()
  missed-once (suc (suc zero))           ()
  missed-once (suc (suc (suc zero)))     ()
  missed-once (suc (suc (suc (suc zero)))) ()

  up-to-five : (t : Nat) → t ≤ 5 → (t ≡ 5) ⊎ (beyond t ≡ 0)
  up-to-five 0 _ = inr refl
  up-to-five 1 _ = inr refl
  up-to-five 2 _ = inr refl
  up-to-five 3 _ = inr refl
  up-to-five 4 _ = inr refl
  up-to-five 5 _ = inl refl
  up-to-five (suc (suc (suc (suc (suc (suc _)))))) ()

------------------------------------------------------------------------
-- 2. Sums over a list

private
  sum-same : (us : List A) {f g : A → Nat} → ((a : A) → a ∈ us → f a ≡ g a) → sum-over us f ≡ sum-over us g
  sum-same []       h = refl
  sum-same (u ∷ us) h = both (sum-same us (λ a m → h a (inr m))) (h u (inl refl))

  sum-below : (us : List A) (f g : A → Nat) → ((a : A) → f a ≤ g a) → sum-over us f ≤ sum-over us g
  sum-below []       f g h = tt
  sum-below (u ∷ us) f g h = +-mono (sum-over us f) (sum-over us g) (f u) (g u) (sum-below us f g h) (h u)

  sum-plus : (us : List A) (f g : A → Nat) → sum-over us (λ a → f a + g a) ≡ sum-over us f + sum-over us g
  sum-plus []       f g = refl
  sum-plus (u ∷ us) f g = trans (cong (_+ (f u + g u)) (sum-plus us f g))
    (arrange (sum-over us f ∷ sum-over us g ∷ f u ∷ g u ∷ []) ((# 0 ⊕ # 1) ⊕ (# 2 ⊕ # 3)) ((# 0 ⊕ # 2) ⊕ (# 1 ⊕ # 3)) refl)

  sum-none : (us : List A) → sum-over us (λ _ → 0) ≡ 0
  sum-none []       = refl
  sum-none (_ ∷ us) = trans (+-zero _) (sum-none us)

  sum-ones : (us : List A) → sum-over us (λ _ → 1) ≡ size us
  sum-ones []       = refl
  sum-ones (_ ∷ us) = trans (+-comm _ 1) (cong suc (sum-ones us))

  -- Fewer places, a smaller sum
  sum-picked : (is ms : List A) (f : A → Nat) → Picked is ms → sum-over is f ≤ sum-over ms f
  sum-picked []       ms       f p             = tt
  sum-picked (i ∷ is) []       f ()
  sum-picked (i ∷ is) (m ∷ ms) f (inl (e , p)) = +-mono (sum-over is f) (sum-over ms f) (f i) (f m) (sum-picked is ms f p) (reflexive (cong f (sym e)))
  sum-picked (i ∷ is) (m ∷ ms) f (inr p)       = ≤-trans (sum-over (i ∷ is) f) (sum-over ms f) (sum-over ms f + f m) (sum-picked (i ∷ is) ms f p) (first-part (sum-over ms f) (f m))

-- Five different members, the newest one last
Among : {n : Nat} → Five n → Set
Among {n} (five l m k j i) = Picked (i ∷ j ∷ k ∷ m ∷ l ∷ []) (names (everyone n))

-- All five of five
the-five : Five 5
the-five = five (inr (inr (inr (inr (inl tt))))) (inr (inr (inr (inl tt)))) (inr (inr (inl tt))) (inr (inl tt)) (inl tt)

------------------------------------------------------------------------

module General {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
               (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
               (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Sums meet number using (singles ; pairs ; with-each ; met-with)
  open Pairs d Shows listed meet meet-exact number number-right using (Some)
  open Fourth d Shows listed meet meet-exact number number-right using (triples ; singles-met ; some-met)
  open Fifth d Shows listed meet meet-exact number number-right using (fours ; exact₅)
  open Members d Shows listed meet meet-exact number number-right using (of-four ; everyone-is ; thin-if)

  ----------------------------------------------------------------------
  -- 3. How many members show a thing

  Shown : X → A → Set
  Shown x a = Shows x a ⊎ (Shows x a → ⊥)

  shown? : (x : X) (a : A) → Shown x a
  shown? x a = by (member? d a (fst (listed x)))
    where
    e = snd (snd (listed x)) a
    by : _ → Shown x a
    by (inl m) = inl (fst e m)
    by (inr k) = inr λ s → k (snd e s)

  private
    one-if : {x : X} {a : A} → Shown x a → Nat
    one-if (inl _) = 1
    one-if (inr _) = 0

    always : {x : X} {a : A} (s : Shown x a) → Shows x a → one-if {x} {a} s ≡ 1
    always (inl _) h = refl
    always (inr k) h = ⊥-elim (k h)

    never-shown : {x : X} {a : A} (s : Shown x a) → (Shows x a → ⊥) → one-if {x} {a} s ≡ 0
    never-shown (inl h) k = ⊥-elim (k h)
    never-shown (inr _) k = refl

  holds : X → A → Nat
  holds x a = one-if {x} {a} (shown? x a)

  times : Family X n → A → Nat
  times {zero}  _        a = 0
  times {suc n} (xs , x) a = times xs a + holds x a

  private
    yes-one : (x : X) (a : A) → Shows x a → holds x a ≡ 1
    yes-one x a = always (shown? x a)

    no-one : (x : X) (a : A) → (Shows x a → ⊥) → holds x a ≡ 0
    no-one x a = never-shown (shown? x a)

    same-holds : (x y : X) (a : A) → Shows x a ⇔ Shows y a → holds x a ≡ holds y a
    same-holds x y a (f , g) = by (shown? x a)
      where
      by : Shown x a → holds x a ≡ holds y a
      by (inl s) = trans (yes-one x a s) (sym (yes-one y a (f s)))
      by (inr k) = trans (no-one x a k) (sym (no-one y a λ s → k (g s)))

    met-yes : (xs : Family X n) (x : X) (a : A) → Shows x a → times (met-with xs x) a ≡ times xs a
    met-yes {zero}  _        x a s = refl
    met-yes {suc n} (xs , y) x a s = both (met-yes xs x a s) (same-holds (meet y x) y a ((λ p → fst (fst (meet-exact y x a) p)) , λ p → snd (meet-exact y x a) (p , s)))

    met-no : (xs : Family X n) (x : X) (a : A) → (Shows x a → ⊥) → times (met-with xs x) a ≡ 0
    met-no {zero}  _        x a k = refl
    met-no {suc n} (xs , y) x a k = both (met-no xs x a k) (no-one (meet y x) a λ p → k (snd (fst (meet-exact y x a) p)))

    -- Choices with one member more: without it, or with it, and then the rest is among what it shares.
    grown : (k : Nat) (xs : Family X n) (x : X) (a : A) → among (times {suc n} (xs , x) a) (suc (suc k)) ≡ among (times xs a) (suc (suc k)) + among (times (met-with xs x) a) (suc k)
    grown k xs x a = by (shown? x a)
      where
      t = times xs a
      by : Shown x a → among (t + holds x a) (suc (suc k)) ≡ among t (suc (suc k)) + among (times (met-with xs x) a) (suc k)
      by (inl s) = trans (cong (λ h → among h (suc (suc k))) (trans (cong (t +_) (yes-one x a s)) (+-comm t 1)))
        (trans (+-comm (among t (suc k)) _) (cong (λ h → among t (suc (suc k)) + among h (suc k)) (sym (met-yes xs x a s))))
      by (inr c) = trans (cong (λ h → among h (suc (suc k))) (trans (cong (t +_) (no-one x a c)) (+-zero t)))
        (trans (sym (+-zero _)) (cong (λ h → among t (suc (suc k)) + among h (suc k)) (sym (met-no xs x a c))))

    some-times : (xs : Family X n) (a : A) → Some xs a → Σ Nat λ p → times xs a ≡ suc p
    some-times {zero}  _        a ()
    some-times {suc n} (xs , x) a (inl s) = let p , e = some-times xs a s in p + holds x a , cong (_+ holds x a) e
    some-times {suc n} (xs , x) a (inr s) = times xs a , trans (cong (times xs a +_) (yes-one x a s)) (+-comm _ 1)

  ----------------------------------------------------------------------
  -- 4. Numbers as sums over things

  module _ (us : List A) (o : Once us) where

    -- `us` has everything that is shown, and maybe more.
    number-over : (x : X) → ((a : A) → Shows x a → a ∈ us) → number x ≡ sum-over us (holds x)
    number-over x h = trans (sym (number-right x zs (once , λ a → (λ m → snd (fst (e a) m)) , λ s → snd (e a) (h a s , s)))) long
      where
      Sifted : List A → Set
      Sifted us = Σ (List A) λ zs → Once zs × (((a : A) → a ∈ zs ⇔ ((a ∈ us) × Shows x a)) × (size zs ≡ sum-over us (holds x)))
      sifted : (us : List A) → Once us → Sifted us
      sifted []       o = [] , (λ a ()) , (λ a → (λ ()) , λ { (() , _) }) , refl
      sifted (u ∷ us) o = by (shown? x u) (sifted us (λ a l m → inr-same (o a (inr l) (inr m))))
        where
        by : Shown x u → Sifted us → Sifted (u ∷ us)
        by (inl s) (zs , z , e , l) = (u ∷ zs) , one-more d u zs (λ m → inl≢inr (o u (inl refl) (inr (fst (fst (e u) m))))) z
          , (λ a → (λ { (inl p) → inl p , subst (Shows x) p s ; (inr m) → let v , w = fst (e a) m in inr v , w }) , λ { (inl p , _) → inl p ; (inr v , w) → inr (snd (e a) (v , w)) })
          , trans (cong suc l) (trans (+-comm 1 _) (cong (sum-over us (holds x) +_) (sym (yes-one x u s))))
        by (inr k) (zs , z , e , l) = zs , z
          , (λ a → (λ m → let v , w = fst (e a) m in inr v , w) , λ { (inl p , w) → ⊥-elim (k (subst (Shows x) (sym p) w)) ; (inr v , w) → snd (e a) (v , w) })
          , trans l (trans (sym (+-zero _)) (cong (sum-over us (holds x) +_) (sym (no-one x u k))))
      all  = sifted us o
      zs   = fst all
      once = fst (snd all)
      e    = fst (snd (snd all))
      long = snd (snd (snd all))

    Covered : Family X n → Set
    Covered xs = (a : A) → Some xs a → a ∈ us

    private
      met-covered : (xs : Family X n) (x : X) → Covered {suc n} (xs , x) → Covered (met-with xs x)
      met-covered xs x h a s = h a (inr (snd (snd (some-met xs x a) s)))

      grow : (k : Nat) (xs : Family X n) (x : X) {p q : Nat} → p ≡ sum-over us (λ a → among (times xs a) (suc (suc k))) → q ≡ sum-over us (λ a → among (times (met-with xs x) a) (suc k)) →
             p + q ≡ sum-over us (λ a → among (times {suc n} (xs , x) a) (suc (suc k)))
      grow k xs x e f = trans (both e f) (trans (sym (sum-plus us _ _)) (sum-same us λ a _ → sym (grown k xs x a)))

    singles-over : (xs : Family X n) → Covered xs → singles xs ≡ sum-over us (times xs)
    singles-over {zero}  _        h = sym (sum-none us)
    singles-over {suc n} (xs , x) h = trans (both (singles-over xs (λ a s → h a (inl s))) (number-over x (λ a s → h a (inr s)))) (sym (sum-plus us (times xs) (holds x)))

    pairs-over : (xs : Family X n) → Covered xs → pairs xs ≡ sum-over us (λ a → among (times xs a) 2)
    pairs-over {zero}  _        h = sym (sum-none us)
    pairs-over {suc n} (xs , x) h = grow 0 xs x (pairs-over xs (λ a s → h a (inl s)))
      (trans (sym (singles-met xs x)) (trans (singles-over (met-with xs x) (met-covered xs x h)) (sum-same us λ a _ → sym (among-one _))))

    triples-over : (xs : Family X n) → Covered xs → triples xs ≡ sum-over us (λ a → among (times xs a) 3)
    triples-over {zero}  _        h = sym (sum-none us)
    triples-over {suc n} (xs , x) h = grow 1 xs x (triples-over xs (λ a s → h a (inl s))) (pairs-over (met-with xs x) (met-covered xs x h))

    fours-over : (xs : Family X n) → Covered xs → fours xs ≡ sum-over us (λ a → among (times xs a) 4)
    fours-over {zero}  _        h = sym (sum-none us)
    fours-over {suc n} (xs , x) h = grow 2 xs x (fours-over xs (λ a s → h a (inl s))) (triples-over (met-with xs x) (met-covered xs x h))

  ----------------------------------------------------------------------
  -- 5. What the sum misses

  missed : Family X n → List A → Nat
  missed xs us = sum-over us (λ a → beyond (times xs a))

  module _ (xs : Family X n) (us : List A) (U : Listing d (Some xs) us) where
    private
      covered : Covered us (fst U) xs
      covered a = snd (snd U a)

    excess : (singles xs + triples xs) + missed xs us ≡ (size us + pairs xs) + fours xs
    excess = trans (cong (_+ missed xs us) (trans (both (singles-over us (fst U) xs covered) (triples-over us (fst U) xs covered)) (sym (sum-plus us _ _))))
      (trans (sym (sum-plus us _ _)) (trans (sum-same us at-each) (trans (sum-plus us _ _) (both (trans (sum-plus us _ _) (both (sum-ones us) (sym (pairs-over us (fst U) xs covered)))) (sym (fours-over us (fst U) xs covered))))))
      where
      at-each : (a : A) → a ∈ us → (times xs a + among (times xs a) 3) + beyond (times xs a) ≡ (1 + among (times xs a) 2) + among (times xs a) 4
      at-each a m = let p , e = some-times xs a (fst (snd U a) m) in subst (λ t → (t + among t 3) + beyond t ≡ (1 + among t 2) + among t 4) (sym e) (one-thing p)

  -- The members of five, as one
  of-five : Family X n → Five n → X
  of-five xs (five a b c e o) = meet (of-four xs (four a b c e)) (at xs o)

  In-five : Family X n → Five n → A → Set
  In-five xs (five a b c e o) v = Shows (at xs a) v × (Shows (at xs b) v × (Shows (at xs c) v × (Shows (at xs e) v × Shows (at xs o) v)))

  five-parts : (xs : Family X n) (f : Five n) (v : A) → Shows (of-five xs f) v ⇔ In-five xs f v
  five-parts xs (five a b c e o) v =
      (λ p → let q , s₅ = fst (meet-exact _ _ v) p ; r , s₄ = fst (meet-exact _ _ v) q ; t , s₃ = fst (meet-exact _ _ v) r ; s₁ , s₂ = fst (meet-exact _ _ v) t in s₁ , s₂ , s₃ , s₄ , s₅)
    , λ { (s₁ , s₂ , s₃ , s₄ , s₅) → snd (meet-exact _ _ v) (snd (meet-exact _ _ v) (snd (meet-exact _ _ v) (snd (meet-exact _ _ v) (s₁ , s₂) , s₃) , s₄) , s₅) }

  private
    times-names : (g : B → X) (ms : Family B m) (a : A) → times (each g ms) a ≡ sum-over (names ms) (λ b → holds (g b) a)
    times-names {m = zero}  g _        a = refl
    times-names {m = suc m} g (ms , b) a = cong (_+ holds (g b) a) (times-names g ms a)

    -- What is in five different members is in five members.
    five-times : (xs : Family X n) (f : Five n) → Among f → (v : A) → In-five xs f v → 5 ≤ times xs v
    five-times {n} xs (five l m k j i) p v (sl , sm , sk , sj , si) = subst (5 ≤_) (trans (sym (times-names (at xs) (everyone n) v)) (cong (λ ys → times ys v) (everyone-is xs)))
      (subst (_≤ sum-over (names (everyone n)) h) (both (both (both (both (yes l sl) (yes m sm)) (yes k sk)) (yes j sj)) (yes i si)) (sum-picked (i ∷ j ∷ k ∷ m ∷ l ∷ []) (names (everyone n)) h p))
      where
      h : Var n → Nat
      h i = holds (at xs i) v
      yes : (i : Var n) → Shows (at xs i) v → h i ≡ 1
      yes i = yes-one (at xs i) v

    in-five-or-not : (xs : Family X n) (f : Five n) → Among f → (v : A) → holds (of-five xs f) v ≤ beyond (times xs v)
    in-five-or-not xs f p v = by (shown? (of-five xs f) v)
      where
      by : Shown (of-five xs f) v → holds (of-five xs f) v ≤ beyond (times xs v)
      by (inl s) = subst (_≤ beyond (times xs v)) (sym (yes-one _ v s)) (missed-once (times xs v) (five-times xs f p v (fst (five-parts xs f v) s)))
      by (inr k) = subst (_≤ beyond (times xs v)) (sym (no-one _ v k)) tt

    in-some : (xs : Family X n) (i : Var n) (a : A) → Shows (at xs i) a → Some xs a
    in-some {suc n} (xs , x) (inl _) a s = inr s
    in-some {suc n} (xs , x) (inr i) a s = inl (in-some xs i a s)

    five-over : (xs : Family X n) (us : List A) (U : Listing d (Some xs) us) (f : Five n) → number (of-five xs f) ≡ sum-over us (holds (of-five xs f))
    five-over xs us U f@(five a _ _ _ _) = number-over us (fst U) (of-five xs f) λ v s → snd (snd U v) (in-some xs a v (fst (fst (five-parts xs f v) s)))

  -- 6. Things in five members

  five-missed : (xs : Family X n) (us : List A) → Listing d (Some xs) us → (f : Five n) → Among f → number (of-five xs f) ≤ missed xs us
  five-missed xs us U f p = subst (_≤ missed xs us) (sym (five-over xs us U f)) (sum-below us (holds (of-five xs f)) (λ v → beyond (times xs v)) (in-five-or-not xs f p))

  five-below : (xs : Family X n) (us : List A) → Listing d (Some xs) us → (f : Five n) → Among f → (singles xs + triples xs) + number (of-five xs f) ≤ (size us + pairs xs) + fours xs
  five-below xs us U f p = subst ((singles xs + triples xs) + number (of-five xs f) ≤_) (excess xs us U) (+-mono (singles xs + triples xs) (singles xs + triples xs) (number (of-five xs f)) (missed xs us) (≤-refl (singles xs + triples xs)) (five-missed xs us U f p))

  -- If each choice of five shares nothing, the sum is right. One that shares nothing says this for itself only.
  all-empty : (xs : Family X n) (us : List A) → Listing d (Some xs) us → ((f : Five n) → Among f → number (of-five xs f) ≡ 0) → singles xs + triples xs ≡ (size us + pairs xs) + fours xs
  all-empty xs us U h = exact₅ xs us U λ v → thin-if xs v λ { i j k m l p (si , sj , sk , sm , sl , _) → none-in (five l m k j i) p v (sl , sm , sk , sj , si) }
    where
    none-in : (f : Five _) → Among f → (v : A) → In-five xs f v → ⊥
    none-in f p v s = by (fst (listed (of-five xs f))) (trans (number-right _ _ (snd (listed (of-five xs f)))) (h f p)) (snd (snd (snd (listed (of-five xs f))) v) (snd (five-parts xs f v) s))
      where
      by : (vs : List A) → size vs ≡ 0 → v ∈ vs → ⊥
      by []       _  ()
      by (_ ∷ _) () _

  ----------------------------------------------------------------------
  -- 7. Exactly five members

  private
    all-there : Among the-five
    all-there = inl (refl , inl (refl , inl (refl , inl (refl , inl (refl , tt)))))

    at-most : (xs : Family X n) (a : A) → times xs a ≤ n
    at-most {zero}  _        a = tt
    at-most {suc n} (xs , x) a = subst (times xs a + holds x a ≤_) (+-comm n 1) (+-mono (times xs a) n (holds x a) 1 (at-most xs a) (by (shown? x a)))
      where
      by : Shown x a → holds x a ≤ 1
      by (inl s) = reflexive (yes-one x a s)
      by (inr k) = subst (_≤ 1) (sym (no-one x a k)) tt

    too-big : (n : Nat) → suc n ≤ n → ⊥
    too-big zero    ()
    too-big (suc n) p = too-big n p

    in-all : (xs : Family X n) (a : A) → times xs a ≡ n → (i : Var n) → Shows (at xs i) a
    in-all {zero}  _        a e ()
    in-all {suc n} (xs , x) a e = by (shown? x a)
      where
      by : Shown x a → (i : Var (suc n)) → Shows (at {n = suc n} (xs , x) i) a
      by (inl s) (inl _) = s
      by (inl s) (inr i) = in-all xs a (cong one-less (trans (trans (+-comm 1 (times xs a)) (cong (times xs a +_) (sym (yes-one x a s)))) e)) i
      by (inr k) _       = ⊥-elim (too-big n (subst (_≤ n) (trans (sym (trans (cong (times xs a +_) (no-one x a k)) (+-zero _))) e) (at-most xs a)))

  five-exact : (xs : Family X 5) (us : List A) → Listing d (Some xs) us → (singles xs + triples xs) + number (of-five xs the-five) ≡ (size us + pairs xs) + fours xs
  five-exact xs us U = trans (cong ((singles xs + triples xs) +_) (trans (five-over xs us U the-five) (sum-same us λ v _ → by v (up-to-five (times xs v) (at-most xs v))))) (excess xs us U)
    where
    by : (v : A) → (times xs v ≡ 5) ⊎ (beyond (times xs v) ≡ 0) → holds (of-five xs the-five) v ≡ beyond (times xs v)
    by v (inl e) = trans (yes-one _ v (snd (five-parts xs the-five v) (there (inr (inr (inr (inr (inl tt))))) , there (inr (inr (inr (inl tt)))) , there (inr (inr (inl tt))) , there (inr (inl tt)) , there (inl tt)))) (cong beyond (sym e))
      where
      there = in-all xs v e
    by v (inr z) = trans (none (holds (of-five xs the-five) v) (subst (holds (of-five xs the-five) v ≤_) z (in-five-or-not xs the-five all-there v))) (sym z)
      where
      none : (k : Nat) → k ≤ 0 → k ≡ 0
      none zero _ = refl
