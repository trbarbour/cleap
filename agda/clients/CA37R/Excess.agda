{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37R, the lower limit after five members are found that share something. CA37E proves how far the sum with fours falls short of the
-- union if five named members share so many tuples. Here:
--
-- * the order of the five doesn't matter, if they differ (`five-below`): CA37F's search starts from an anchor, so its five come in any order;
-- * what is found may be added to CA36E's lower limit, whatever fours are still lacking (`with-excess-right`).
--
-- Section 3 repeats steps of CA36E's proof that it keeps private: what the sum takes for the fours is at least their number.
module CA37R.Excess where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Bag using (Discrete ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (choose ; smaller ; smaller-greatest ; +-zero ; +-comm ; +-assoc ; +-mono ; reflexive ; difference-least)
open import CA13H.Language using (Var ; _⇔_)
open import CA15C.Finite using (size)
open import CA28P.Lists using (Listing)
open import CA29D.Exact using () renaming (module General to Pairs)
open import CA29D.Forest using (Family ; at ; module Sums)
open import CA30E.Grow using (each ; everyone)
open import CA30R.Ledger using (Ledger)
open import CA30R.Spend using (Question ; triple)
open import CA31D.Right using () renaming (module Tight to Two)
open import CA31E.Resume using (unasked)
open import CA31F.Right using (module Kept)
open import CA32P.Escape using (answer ; known)
open import CA32P.Right using (module Finish)
open import CA33D.Classes using (is-zero ; Reading ; reading ; amount ; missing ; read ; all-singles)
open import CA33D.Fourth renaming (module General to Fourth)
open import CA33D.Right using (module Decides)
open import CA34H.Cliques using (apart ; names)
open import CA34H.Right using (module Certain ; sum-over)
open import CA35D.Right using (Picked ; All-in ; only-if)
open import CA35E.Cycle using (same-var)
open import CA35E.Right using (same-var-is)
open import CA35R.Right using (module Leaving)
open import CA36E.Fifth renaming (module General to Fifth)
open import CA36E.Members renaming (module General to Members)
open import CA36E.Quads
open import CA36E.Sums
open import CA36E.Right using (module Fifths)
open import CA37E.Rows using (among ; beyond) renaming (module General to Rows)
open import CA37F.Right using (Differ)
open import CA37R.Client using (lower-with ; at-least-with)

private variable
  A B : Set
  m n : Nat

private
  both : {a b c e : Nat} → a ≡ b → c ≡ e → a + c ≡ b + e
  both refl refl = refl

  no : true ≡ false → ⊥
  no ()

  chosen : (P : B → Set) (b : Bool) {x y : B} → (b ≡ true → P x) → (b ≡ false → P y) → P (choose b x y)
  chosen P true  f g = f refl
  chosen P false f g = g refl

  yes-both : (a b : Bool) → choose a b false ≡ true → (a ≡ true) × (b ≡ true)
  yes-both true  b e = refl , e
  yes-both false b ()

  both-yes : {a b : Bool} → a ≡ true → b ≡ true → choose a b false ≡ true
  both-yes refl refl = refl

  same-four-is : (f g : Four n) → same-four f g ≡ true → f ≡ g
  same-four-is {n} (four a b c e) (four a′ b′ c′ e′) h =
    let p , h₁ = yes-both (same-var n a a′) _ h ; q , h₂ = yes-both (same-var n b b′) _ h₁ ; r , s = yes-both (same-var n c c′) _ h₂
    in all-four (same-var-is n a a′ p) (same-var-is n b b′ q) (same-var-is n c c′ r) (same-var-is n e e′ s)
    where
    all-four : a ≡ a′ → b ≡ b′ → c ≡ c′ → e ≡ e′ → four a b c e ≡ four a′ b′ c′ e′
    all-four refl refl refl refl = refl

  first-part : (a b : Nat) → a ≤ a + b
  first-part zero    b = tt
  first-part (suc a) b = first-part a b

  second-part : (a b : Nat) → b ≤ a + b
  second-part a b = subst (b ≤_) (+-comm b a) (first-part b a)

  -- Who is in five members is missed at least once.
  once-missed : (t : Nat) → 5 ≤ t → 1 ≤ beyond t
  once-missed (suc (suc (suc (suc (suc r))))) _ = go 3 1 (go 2 1 (go 1 1 (go 0 1 tt)))
    where
    -- a choice of k + 1 among d + r + 1 is at least a choice of k among d + r
    go : (k c : Nat) → c ≤ among (k + r) k → c ≤ among (suc (k + r)) (suc k)
    go k c h = ≤-trans c (among (k + r) k) (among (suc (k + r)) (suc k)) h (first-part (among (k + r) k) (among (k + r) (suc k)))
  once-missed zero                             ()
  once-missed (suc zero)                       ()
  once-missed (suc (suc zero))                 ()
  once-missed (suc (suc (suc zero)))           ()
  once-missed (suc (suc (suc (suc zero))))     ()

------------------------------------------------------------------------
-- 1. Different members, without the newest one

  olds : List (Var (suc n)) → List (Var n)
  olds []           = []
  olds (inl _ ∷ is) = olds is
  olds (inr i ∷ is) = i ∷ olds is

  olds-in : {P : Var (suc n) → Set} (is : List (Var (suc n))) → All-in P is → All-in (λ i → P (inr i)) (olds is)
  olds-in []           h       = tt
  olds-in (inl _ ∷ is) (_ , h) = olds-in is h
  olds-in (inr i ∷ is) (p , h) = p , olds-in is h

  olds-differ : (is : List (Var (suc n))) → Differ is → Differ (olds is)
  olds-differ []           h       = tt
  olds-differ (inl _ ∷ is) (_ , h) = olds-differ is h
  olds-differ (inr i ∷ is) (p , h) = loosen (olds is) (olds-in is p) , olds-differ is h
    where
    loosen : (ks : List (Var _)) → All-in (λ k → inr i ≡ inr k → ⊥) ks → All-in (λ k → i ≡ k → ⊥) ks
    loosen []       _       = tt
    loosen (k ∷ ks) (q , h) = (λ e → q (cong inr e)) , loosen ks h

  -- Without the newest one there are as many.
  no-newest : (is : List (Var (suc n))) → All-in (λ i → inl tt ≡ i → ⊥) is → size is ≤ size (olds is)
  no-newest []            h       = tt
  no-newest (inl tt ∷ is) (p , h) = ⊥-elim (p refl)
  no-newest (inr i ∷ is)  (p , h) = no-newest is h

  -- It is there once at most.
  one-less : {P : Var (suc n) → Set} (is : List (Var (suc n))) → Differ is → All-in P is → (size is ≤ size (olds is)) ⊎ (P (inl tt) × (size is ≤ suc (size (olds is))))
  one-less []            d       h       = inl tt
  one-less (inl tt ∷ is) (q , d) (p , h) = inr (p , no-newest is q)
  one-less (inr i ∷ is)  (q , d) (p , h) = by (one-less is d h)
    where
    by : _ → _
    by (inl l)       = inl l
    by (inr (r , l)) = inr (r , l)

------------------------------------------------------------------------

module Certified {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
                 (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
                 (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Sums meet number using (singles ; pairs)
  open Pairs d Shows listed meet meet-exact number number-right using (Some)
  open Two d Shows listed meet meet-exact number number-right using (Sound)
  open Finish d Shows listed meet meet-exact number number-right using (known-right)
  open Kept d Shows listed meet meet-exact number number-right using (fewer)
  open Fourth d Shows listed meet meet-exact number number-right using (triples)
  open Decides d Shows listed meet meet-exact number number-right using (read-right)
  open Certain d Shows listed meet meet-exact number number-right using (apart-empty ; pairs-total ; triples-total)
  open Leaving d Shows listed meet meet-exact number number-right using (In-four ; always-named)
  open Fifth d Shows listed meet meet-exact number number-right using (fours)
  open Members d Shows listed meet meet-exact number number-right using (of-four ; fours-are)
  open Fifths d Shows listed meet meet-exact number number-right using (Sound₄) renaming (Share to Shared ; asked₄ to their-number)
  open Rows d Shows listed meet meet-exact number number-right using (shown? ; Shown ; holds ; times ; missed ; excess ; number-over)

  ----------------------------------------------------------------------
  -- 2. Five different members, in any order

  private
    yes-one : (x : X) (v : A) → Shows x v → holds x v ≡ 1
    yes-one x v s with shown? x v
    ... | inl _ = refl
    ... | inr k = ⊥-elim (k s)

    no-one : (x : X) (v : A) → (Shows x v → ⊥) → holds x v ≡ 0
    no-one x v k with shown? x v
    ... | inl s = ⊥-elim (k s)
    ... | inr _ = refl

    sum-below : (us : List A) (f g : A → Nat) → ((a : A) → f a ≤ g a) → sum-over us f ≤ sum-over us g
    sum-below []       f g h = tt
    sum-below (u ∷ us) f g h = +-mono (sum-over us f) (sum-over us g) (f u) (g u) (sum-below us f g h) (h u)

  -- What all of these members show is in at least so many.
  that-many : (xs : Family X n) (v : A) (is : List (Var n)) → Differ is → All-in (λ i → Shows (at xs i) v) is → size is ≤ times xs v
  that-many {zero}  _        v []       _ _ = tt
  that-many {zero}  _        v (() ∷ _) _ _
  that-many {suc n} (xs , x) v is       d h = by (one-less is d h)
    where
    earlier : size (olds is) ≤ times xs v
    earlier = that-many xs v (olds is) (olds-differ is d) (olds-in is h)
    by : _ → size is ≤ times xs v + holds x v
    by (inl l)       = ≤-trans (size is) (size (olds is)) (times xs v + holds x v) l (≤-trans (size (olds is)) (times xs v) (times xs v + holds x v) earlier (first-part (times xs v) (holds x v)))
    by (inr (s , l)) = subst (λ h → size is ≤ times xs v + h) (sym (yes-one x v s))
      (≤-trans (size is) (suc (size (olds is))) (times xs v + 1) l (subst (suc (size (olds is)) ≤_) (+-comm 1 (times xs v)) earlier))

  module _ (xs : Family X n) (us : List A) (U : Listing d (Some xs) us) where

    -- `y` shows nothing but what all five show. Then the sum with fours is too small by all that `y` has.
    five-below : (y : X) (is : List (Var n)) → size is ≡ 5 → Differ is → ((v : A) → Shows y v → All-in (λ i → Shows (at xs i) v) is) →
                 (singles xs + triples xs) + number y ≤ (size us + pairs xs) + fours xs
    five-below y is long d h = subst ((singles xs + triples xs) + number y ≤_) (excess xs us U)
        (+-mono (singles xs + triples xs) (singles xs + triples xs) (number y) (missed xs us) (≤-refl (singles xs + triples xs))
          (subst (_≤ missed xs us) (sym (number-over us (fst U) y covered)) (sum-below us (holds y) (λ v → beyond (times xs v)) each-one)))
      where
      five-times : (v : A) → Shows y v → 5 ≤ times xs v
      five-times v s = subst (_≤ times xs v) long (that-many xs v is d (h v s))
      in-some : {n : Nat} (xs : Family X n) (i : Var n) (v : A) → Shows (at xs i) v → Some xs v
      in-some {suc n} (xs , x) (inl _) v s = inr s
      in-some {suc n} (xs , x) (inr i) v s = inl (in-some xs i v s)
      covered : (v : A) → Shows y v → v ∈ us
      covered v s = snd (snd U v) (first is long (h v s))
        where
        first : (is : List (Var n)) → size is ≡ 5 → All-in (λ i → Shows (at xs i) v) is → Some xs v
        first []      ()
        first (i ∷ _) _ (p , _) = in-some xs i v p
      each-one : (v : A) → holds y v ≤ beyond (times xs v)
      each-one v = by (shown? y v)
        where
        by : Shown y v → holds y v ≤ beyond (times xs v)
        by (inl s) = subst (_≤ beyond (times xs v)) (sym (yes-one y v s)) (once-missed (times xs v) (five-times v s))
        by (inr k) = subst (_≤ beyond (times xs v)) (sym (no-one y v k)) tt

  ----------------------------------------------------------------------
  -- 3. The sum takes at least the number of fours

  private
    into : (x y : X) (v : A) → Shows x v → Shows y v → Shows (meet x y) v
    into x y v p q = snd (meet-exact x y v) (p , q)

    out : (x y : X) (v : A) → Shows (meet x y) v → Shows x v × Shows y v
    out x y v = fst (meet-exact x y v)

    none-or-some : (x : X) → (number x ≡ 0) ⊎ Σ A (Shows x)
    none-or-some x = by (fst (listed x)) refl
      where
      by : (vs : List A) → fst (listed x) ≡ vs → (number x ≡ 0) ⊎ Σ A (Shows x)
      by []       e = inl (trans (sym (number-right x (fst (listed x)) (snd (listed x)))) (cong size e))
      by (v ∷ vs) e = inr (v , fst (snd (snd (listed x)) v) (subst (v ∈_) (sym e) (inl refl)))

    shows-nothing : (x : X) → number x ≡ 0 → (v : A) → Shows x v → ⊥
    shows-nothing x e v p = none (fst (listed x)) (trans (number-right x (fst (listed x)) (snd (listed x))) e) (snd (snd (snd (listed x)) v) p)
      where
      none : (xs : List A) → size xs ≡ 0 → v ∈ xs → ⊥
      none []       _  ()
      none (x ∷ xs) () _

    singles-are : (ys : Family X m) → all-singles (each number ys) ≡ singles ys
    singles-are {zero}  _        = refl
    singles-are {suc m} (ys , y) = cong (_+ number y) (singles-are ys)

  module _ {n : Nat} (xs : Family X n) where
    private
      N     = each number xs
      asked = answer meet number xs
      ms    = names (everyone n)

      asked₄ : Four n → Nat
      asked₄ = their-number xs

      Share : Four n → Set
      Share = Shared xs

      parts : (f : Four n) (v : A) → Shows (of-four xs f) v ⇔ In-four xs f v
      parts (four a b c e) v = (λ p → let q , z = out _ _ v p ; r , y = out _ _ v q ; w , x = out _ _ v r in w , x , y , z)
        , λ { (w , x , y , z) → into _ _ v (into _ _ v (into _ _ v w x) y) z }

    module _ (st : Answers n) (s₄ : Sound₄ xs st) where
      private
        answer-right : (f : Four n) (v : Nat) → answer-to st f ≡ just v → v ≡ asked₄ f
        answer-right f v = go st s₄
          where
          go : (st : Answers n) → Sound₄ xs st → answer-to st f ≡ just v → v ≡ asked₄ f
          go []             _        ()
          go ((g , w) ∷ st) (e , es) = chosen (λ a → a ≡ just v → v ≡ asked₄ f) (same-four f g)
            (λ y h → trans (sym (cong (λ { (just x) → x ; nothing → v }) h)) (trans e (cong asked₄ (sym (same-four-is f g y))))) (λ _ → go st es)

      module _ (t : Ledger n) (s : Sound xs t) where
        private
          G  = all-groups t
          P  = read N t (pairs-in G)
          R  = read N t (triples-in G)
          C  = uncovered-in N t G
          S  = add-up N t st
          S₁ = all-singles N

          near-if : (a b : Var n) (v : A) → Shows (at xs a) v → Shows (at xs b) v → apart t a b ≡ false
          near-if a b v p q = by (apart t a b) refl
            where
            by : (c : Bool) → apart t a b ≡ c → c ≡ false
            by false _ = refl
            by true  z = ⊥-elim (shows-nothing _ (apart-empty xs t s a b z) v (into (at xs a) (at xs b) v p q))

          candidate : missing R ≡ [] → (i j k m : Var n) → Picked (i ∷ j ∷ k ∷ m ∷ []) ms → Share (four m k j i) → four m k j i ∈ C
          candidate r i j k m p (v , h) = always-named xs t s r i j k m p v h

          left-out-is-none : missing R ≡ [] → (i j k m : Var n) → Picked (i ∷ j ∷ k ∷ m ∷ []) ms → Out t N m k j i → asked₄ (four m k j i) ≡ 0
          left-out-is-none r i j k m p o = by (none-or-some (of-four xs (four m k j i)))
            where
            by : _ → asked₄ (four m k j i) ≡ 0
            by (inl z)       = z
            by (inr (v , h)) = ⊥-elim (against o)
              where
              shown-by = fst (parts (four m k j i) v) h
              sm = fst shown-by
              sk = fst (snd shown-by)
              sj = fst (snd (snd shown-by))
              si = snd (snd (snd shown-by))
              each-three = snd (only-if t N ms (four m k j i) (candidate r i j k m p (v , shown-by)))
              against : Out t N m k j i → ⊥
              against (ji z)         = no (trans (sym z) (near-if j i v sj si))
              against (ki z)         = no (trans (sym z) (near-if k i v sk si))
              against (mi z)         = no (trans (sym z) (near-if m i v sm si))
              against (kj z)         = no (trans (sym z) (near-if k j v sk sj))
              against (mj z)         = no (trans (sym z) (near-if m j v sm sj))
              against (mk z)         = no (trans (sym z) (near-if m k v sm sk))
              against (older z)      = no (trans (sym (fst each-three)) z)
              against (others-are z) = no (trans (sym (both-yes (fst (snd each-three)) (both-yes (fst (snd (snd each-three))) (snd (snd (snd each-three)))))) z)

          candidates-total : missing R ≡ [] → total₄ asked₄ C ≡ fours xs
          candidates-total r = trans (four-total t N asked₄ ms (left-out-is-none r)) (fours-are xs)

          -- What a ledger says of three that share something by it
          its-number : (a b c : Var n) → some-in N t (triple a b c) ≡ true → known N t (triple a b c) ≡ asked (triple a b c)
          its-number a b c y = by (unasked N t (triple a b c)) refl y
            where
            by : (b′ : Bool) → unasked N t (triple a b c) ≡ b′ → choose b′ false (choose (is-zero (known N t (triple a b c))) false true) ≡ true → known N t (triple a b c) ≡ asked (triple a b c)
            by true  _ ()
            by false u _ = known-right xs t (triple a b c) s u

          least-enough : (f : Four n) → f ∈ C → asked₄ f ≤ least N t st f
          least-enough f@(four m k j i) p = smaller-greatest (smaller (K m k j) (K m k i)) (smaller (K m j i) (K k j i)) (asked₄ f)
              (smaller-greatest (K m k j) (K m k i) (asked₄ f) (under m k j mkj λ v h → fst h , fst (snd h) , fst (snd (snd h))) (under m k i mki λ v h → fst h , fst (snd h) , snd (snd (snd h))))
              (smaller-greatest (K m j i) (K k j i) (asked₄ f) (under m j i mji λ v h → fst h , fst (snd (snd h)) , snd (snd (snd h))) (under k j i kji λ v h → fst (snd h) , fst (snd (snd h)) , snd (snd (snd h))))
            where
            K : (a b c : Var n) → Nat
            K a b c = known N t (triple a b c)
            each-three = snd (only-if t N ms f p)
            kji = fst each-three
            mji = fst (snd each-three)
            mki = fst (snd (snd each-three))
            mkj = snd (snd (snd each-three))
            under : (a b c : Var n) → some-in N t (triple a b c) ≡ true → ((v : A) → In-four xs f v → Shows (at xs a) v × (Shows (at xs b) v × Shows (at xs c) v)) → asked₄ f ≤ known N t (triple a b c)
            under a b c y g = subst (asked₄ f ≤_) (sym (its-number a b c y)) (fewer (of-four xs f) (meet (meet (at xs a) (at xs b)) (at xs c))
              λ v q → let sa , sb , sc = g v (fst (parts f v) q) in into _ _ v (into _ _ v sa sb) sc)

          never-low : (fs : List (Four n)) → ((f : Four n) → f ∈ fs → f ∈ C) → total₄ asked₄ fs ≤ total (S fs)
          never-low []       h = tt
          never-low (f ∷ fs) h = by (answer-to st f) refl
            where
            rest = never-low fs (λ g p → h g (inr p))
            by : (a : Maybe Nat) → answer-to st f ≡ a → total₄ asked₄ fs + asked₄ f ≤ total (one-more N t st f (S fs) a)
            by nothing  _ = +-mono (total₄ asked₄ fs) (total (S fs)) (asked₄ f) (least N t st f) rest (least-enough f (h f (inl refl)))
            by (just w) e = +-mono (total₄ asked₄ fs) (total (S fs)) (asked₄ f) w rest (reflexive (sym (answer-right f w e)))

        --------------------------------------------------------------
        -- 4. The limit

        module _ (us : List A) (U : Listing d (Some xs) us) where
          private
            sums-are : missing P ≡ [] → missing R ≡ [] → (S₁ + amount R ≡ singles xs + triples xs) × (amount P ≡ pairs xs)
            sums-are p r = both (singles-are xs) (trans (read-right xs t s (triples-in G) r) (triples-total xs t s)) , trans (read-right xs t s (pairs-in G) p) (pairs-total xs t s)

          -- `e` may be added if CA37E's inequality holds for it.
          with-excess-right : (e : Nat) → (singles xs + triples xs) + e ≤ (size us + pairs xs) + fours xs → at-least-with e N t st ≤ size us
          with-excess-right x below = by P R refl refl
            where
            by : (P′ R′ : Reading n) → P ≡ P′ → R ≡ R′ → lower-with x S₁ P′ R′ (total (S C)) ≤ size us
            by (reading _ (_ ∷ _)) _                   _ _ = tt
            by (reading _ [])      (reading _ (_ ∷ _)) _ _ = tt
            by (reading p [])      (reading r [])      e f = difference-least ((S₁ + r) + x) (p + total (S C)) (size us)
              (subst (_≤ (p + total (S C)) + size us) (cong (_+ x) (trans (sym (fst sums)) (cong (λ R → S₁ + amount R) f)))
                (≤-trans ((singles xs + triples xs) + x) ((size us + pairs xs) + fours xs) ((p + total (S C)) + size us) below
                  (subst (_≤ (p + total (S C)) + size us) (trans (+-comm (pairs xs + fours xs) (size us)) (sym (+-assoc (size us) (pairs xs) (fours xs))))
                    (+-mono (pairs xs + fours xs) (p + total (S C)) (size us) (size us)
                      (+-mono (pairs xs) p (fours xs) (total (S C)) (reflexive (trans (sym (snd sums)) (cong amount e)))
                        (subst (_≤ total (S C)) (candidates-total (cong missing f)) (never-low C (λ _ q → q)))) (≤-refl (size us))))))
              where sums = sums-are (cong missing e) (cong missing f)
