{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36E, the theorems, for members that each show finitely many things, and then for CA27F's blocks. The ledger is sound, and each
-- answer for four is their number.
--
-- * If the verdict is a number, it is the number of the union, and of each five members some four share nothing.
-- * If five are named, each four of them share something. So no more answers can help this test.
-- * If a tuple is in five members, there is never a number.
-- * `at-least` is never above the union, whatever is lacking or shared.
-- * With all answers there is a number, or five are named.
-- * Where CA35D has a number, this is the same one, with any answers for fours, true or not.
module CA36E.Right where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Bag using (Discrete ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; smaller ; smaller-greatest ; +-zero ; +-comm ; +-assoc ; +-mono ; reflexive ; difference-least)
open import CA13H.Language using (Val ; Var ; _⇔_)
open import CA15C.Finite using (size ; val-discrete)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA28P.Lists using (Listing)
open import CA29D.Exact using () renaming (module General to Pairs)
open import CA29D.Forest using (Family ; at ; module Sums)
import CA29D.OfBlocks as D
open import CA30E.Grow using (each ; everyone)
open import CA30R.Ledger
open import CA30R.Spend using (Question ; pair ; triple)
open import CA31D.Right using () renaming (module Tight to Two)
open import CA31E.Resume using (unasked)
open import CA31F.Right using (module Kept)
open import CA32E.Right using (AllHave)
open import CA32P.Escape using (answer ; known)
open import CA32P.Right using (module Finish)
open import CA33D.Classes using (is-zero ; Reading ; reading ; amount ; missing ; read ; all-singles)
open import CA33D.Fourth renaming (module General to Fourth)
open import CA33D.Right using (module Decides)
open import CA34H.Cliques using (apart ; near ; names ; groups)
open import CA34H.Right using (module Certain)
open import CA35D.Right using (Picked ; All-in ; into-below ; from-below ; only-if)
import CA35D.Triples as Old
open import CA35E.Cycle using (same-var)
open import CA35E.Right using (same-var-is)
open import CA35R.Right using (module Leaving)
open import CA36E.Fifth renaming (module General to Fifth)
open import CA36E.Members renaming (module General to Members)
open import CA36E.Quads
open import CA36E.Sums

private variable
  A B : Set
  m n : Nat

private
  both : {a b c e : Nat} → a ≡ b → c ≡ e → a + c ≡ b + e
  both refl refl = refl

  taken-back : (u m k : Nat) → u + m ≡ k → (k - m) ≡ u
  taken-back u zero    k       e = trans (sym e) (+-zero u)
  taken-back u (suc m) zero    e = ⊥-elim (no-suc (trans (sym (+-comm u (suc m))) e))
    where
    no-suc : {a : Nat} → suc a ≡ 0 → ⊥
    no-suc ()
  taken-back u (suc m) (suc k) e = taken-back u m k (down (trans (sym (trans (+-comm u (suc m)) (cong suc (+-comm m u)))) e))
    where
    down : {a b : Nat} → suc a ≡ suc b → a ≡ b
    down = cong λ { zero → zero ; (suc a) → a }

  not-in-none : {a : A} → a ∈ [] → ⊥
  not-in-none ()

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

  larger-below : (a b u : Nat) → a ≤ u → b ≤ u → larger a b ≤ u
  larger-below a b u p q = chosen (_≤ u) (a ≤ᵇ b) (λ _ → q) (λ _ → p)

  -- Some of those that are picked
  fewer-picked : (is js ms : List A) → Picked is js → Picked js ms → Picked is ms
  fewer-picked []       js       ms       p q = tt
  fewer-picked (i ∷ is) []       ms       () q
  fewer-picked (i ∷ is) (j ∷ js) []       p ()
  fewer-picked (i ∷ is) (j ∷ js) (m ∷ ms) (inl (e , p)) (inl (f , q)) = inl (trans f e , fewer-picked is js ms p q)
  fewer-picked (i ∷ is) (j ∷ js) (m ∷ ms) (inr p)       (inl (_ , q)) = inr (fewer-picked (i ∷ is) js ms p q)
  fewer-picked (i ∷ is) (j ∷ js) (m ∷ ms) p             (inr q)       = inr (fewer-picked (i ∷ is) (j ∷ js) ms p q)

  same-four-is : (f g : Four n) → same-four f g ≡ true → f ≡ g
  same-four-is {n} (four a b c e) (four a′ b′ c′ e′) h =
    let p , h₁ = yes-both (same-var n a a′) _ h ; q , h₂ = yes-both (same-var n b b′) _ h₁ ; r , s = yes-both (same-var n c c′) _ h₂
    in all-four (same-var-is n a a′ p) (same-var-is n b b′ q) (same-var-is n c c′ r) (same-var-is n e e′ s)
    where
    all-four : a ≡ a′ → b ≡ b′ → c ≡ c′ → e ≡ e′ → four a b c e ≡ four a′ b′ c′ e′
    all-four refl refl refl refl = refl

------------------------------------------------------------------------
-- 1. What a verdict says of its parts

  decided-is : (w : Nat) (fs : List (Five n)) (p r : Reading n) (q : Sum₄ n) (u : Nat) → decided w fs p r q ≡ number-is u →
               (fs ≡ []) × ((missing p ≡ []) × ((missing r ≡ []) × ((others q ≡ []) × ((w + amount r) - (amount p + total q) ≡ u))))
  decided-is w []       (reading p [])      (reading r [])      (sum₄ q [])      u e = refl , refl , refl , refl , cong (λ { (number-is v) → v ; _ → u }) e
  decided-is w []       (reading p [])      (reading r [])      (sum₄ q (_ ∷ _)) u ()
  decided-is w []       (reading p [])      (reading r (_ ∷ _)) _                u ()
  decided-is w []       (reading p (_ ∷ _)) _                   _                u ()
  decided-is w (_ ∷ _)  _                   _                   _                u ()

  -- Five that are named, among those that were found
  named-is : (w : Nat) (cs : List (Four n)) (gs : List (Five n)) (p r : Reading n) (q : Sum₄ n) {f : Five n} {fs : List (Five n)} → decided w (needed-fives cs gs) p r q ≡ five-share f fs → f ∈ gs
  named-is w []       gs       (reading p [])      (reading r [])      (sum₄ q [])      ()
  named-is w []       gs       (reading p [])      (reading r [])      (sum₄ q (_ ∷ _)) ()
  named-is w []       gs       (reading p [])      (reading r (_ ∷ _)) _                ()
  named-is w []       gs       (reading p (_ ∷ _)) _                   _                ()
  named-is w (_ ∷ _)  []       (reading p [])      (reading r [])      (sum₄ q [])      ()
  named-is w (_ ∷ _)  []       (reading p [])      (reading r [])      (sum₄ q (_ ∷ _)) ()
  named-is w (_ ∷ _)  []       (reading p [])      (reading r (_ ∷ _)) _                ()
  named-is w (_ ∷ _)  []       (reading p (_ ∷ _)) _                   _                ()
  named-is w (_ ∷ _)  (g ∷ gs) _                   _                   _                e = inl (cong (λ { (five-share h _) → h ; _ → g }) e)

  old-decided-is : (w : Nat) (fs : List (Four n)) (p r : Reading n) (u : Nat) → Old.decided w fs p r ≡ Old.number-is u →
                   (fs ≡ []) × ((missing p ≡ []) × ((missing r ≡ []) × ((w + amount r) - amount p ≡ u)))
  old-decided-is w []       (reading p [])      (reading r [])      u e = refl , refl , refl , cong (λ { (Old.number-is v) → v ; _ → u }) e
  old-decided-is w []       (reading p [])      (reading r (_ ∷ _)) u ()
  old-decided-is w []       (reading p (_ ∷ _)) _                   u ()
  old-decided-is w (_ ∷ _)  _                   _                   u ()

-- Wherever CA35D's verdict is a number, this one is the same. That holds for any ledger and any answers.
suffices : (ns : Family Nat n) (t : Ledger n) (st : Answers n) (u : Nat) → Old.verdict ns t ≡ Old.number-is u → verdict ns t st ≡ number-is u
suffices ns t st u e = by (uncovered-in ns t (all-groups t)) (read ns t (pairs-in (all-groups t))) (read ns t (triples-in (all-groups t)))
    (old-decided-is (all-singles ns) (uncovered-in ns t (all-groups t)) (read ns t (pairs-in (all-groups t))) (read ns t (triples-in (all-groups t))) u e)
  where
  by : (cs : List (Four _)) (P R : Reading _) → (cs ≡ []) × ((missing P ≡ []) × ((missing R ≡ []) × ((all-singles ns + amount R) - amount P ≡ u))) →
       decided (all-singles ns) (needed-fives cs (all-fives ns t st)) P R (add-up ns t st cs) ≡ number-is u
  by []      (reading p [])      (reading r [])      (_ , _ , _ , h) = cong number-is (trans (cong ((all-singles ns + r) -_) (+-zero p)) h)
  by []      (reading _ (_ ∷ _)) _                   (_ , () , _)
  by []      (reading _ [])      (reading _ (_ ∷ _)) (_ , _ , () , _)
  by (_ ∷ _) _                   _                   (() , _)

------------------------------------------------------------------------

module Fifths {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
              (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
              (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Sums meet number using (singles ; pairs)
  open Pairs d Shows listed meet meet-exact number number-right using (Some)
  open Two d Shows listed meet meet-exact number number-right using (Sound)
  open Finish d Shows listed meet meet-exact number number-right using (Inside ; known-right)
  open Kept d Shows listed meet meet-exact number number-right using (fewer)
  open Fourth d Shows listed meet meet-exact number number-right using (triples)
  open Decides d Shows listed meet meet-exact number number-right using (read-right ; all-read)
  open Certain d Shows listed meet meet-exact number number-right using (apart-empty ; pairs-total ; triples-total)
  open Leaving d Shows listed meet meet-exact number number-right using (In-four ; always-named)
  open Fifth d Shows listed meet meet-exact number number-right using (fours ; never-below ; exact₅)
  open Members d Shows listed meet meet-exact number number-right using (of-four ; fours-are ; thin-if)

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
    asked₄ f = number (of-four xs f)

    private
      parts : (f : Four n) (v : A) → Shows (of-four xs f) v ⇔ In-four xs f v
      parts (four a b c e) v = (λ p → let q , z = out _ _ v p ; r , y = out _ _ v q ; w , x = out _ _ v r in w , x , y , z)
        , λ { (w , x , y , z) → into _ _ v (into _ _ v (into _ _ v w x) y) z }

    -- Each answer is the number of its four.
    Sound₄ : Answers n → Set
    Sound₄ []             = ⊤
    Sound₄ ((f , v) ∷ st) = (v ≡ asked₄ f) × Sound₄ st

    -- Some tuple is in all four members.
    Share : Four n → Set
    Share f = Σ A (In-four xs f)

    -- Of these five members, some four share nothing.
    One-is-empty : (i j k m l : Var n) → Set
    One-is-empty i j k m l = (asked₄ (four m k j i) ≡ 0) ⊎ ((asked₄ (four l k j i) ≡ 0) ⊎ ((asked₄ (four l m j i) ≡ 0) ⊎ ((asked₄ (four l m k i) ≡ 0) ⊎ (asked₄ (four l m k j) ≡ 0))))

    All-share : Five n → Set
    All-share (five l m k j i) = Share (four m k j i) × (Share (four l k j i) × (Share (four l m j i) × (Share (four l m k i) × Share (four l m k j))))

    module _ (st : Answers n) (s₄ : Sound₄ st) where

      private
        answer-right : (f : Four n) (v : Nat) → answer-to st f ≡ just v → v ≡ asked₄ f
        answer-right f v = go st s₄
          where
          go : (st : Answers n) → Sound₄ st → answer-to st f ≡ just v → v ≡ asked₄ f
          go []             _        ()
          go ((g , w) ∷ st) (e , es) = chosen (λ a → a ≡ just v → v ≡ asked₄ f) (same-four f g)
            (λ y h → trans (sym (cong (λ { (just x) → x ; nothing → v }) h)) (trans e (cong asked₄ (sym (same-four-is f g y))))) (λ _ → go st es)

        -- What the answers call shared is.
        really : (f : Four n) → shared-by st f ≡ true → Share f
        really f y = by (answer-to st f) refl y
          where
          by : (a : Maybe Nat) → answer-to st f ≡ a → not-none a ≡ true → Share f
          by nothing        _ ()
          by (just zero)    _ ()
          by (just (suc w)) e _ = from (none-or-some (of-four xs f))
            where
            from : _ → Share f
            from (inr (v , p)) = v , fst (parts f v) p
            from (inl z)       = ⊥-elim (no-suc (trans (answer-right f (suc w) e) z))
              where
              no-suc : suc w ≡ 0 → ⊥
              no-suc ()

        shared-if : (f : Four n) (w : Nat) → answer-to st f ≡ just w → Share f → shared-by st f ≡ true
        shared-if f w e (v , h) = trans (cong not-none e) (by w (answer-right f w e))
          where
          by : (w : Nat) → w ≡ asked₄ f → not-none (just w) ≡ true
          by zero    z = ⊥-elim (shows-nothing (of-four xs f) (sym z) v (snd (parts f v) h))
          by (suc _) _ = refl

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

        ----------------------------------------------------------------
        -- 2. The sum of the fours

        private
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

          exact-sum : (fs : List (Four n)) → others (S fs) ≡ [] → total (S fs) ≡ total₄ asked₄ fs
          exact-sum []       e = refl
          exact-sum (f ∷ fs) e = by (answer-to st f) refl e
            where
            by : (a : Maybe Nat) → answer-to st f ≡ a → others (one-more N t st f (S fs) a) ≡ [] → total (one-more N t st f (S fs) a) ≡ total₄ asked₄ fs + asked₄ f
            by nothing  _ ()
            by (just w) h e = both (exact-sum fs e) (answer-right f w h)

          answered-in : (fs : List (Four n)) → others (S fs) ≡ [] → (f : Four n) → f ∈ fs → Σ Nat λ w → answer-to st f ≡ just w
          answered-in []       e f ()
          answered-in (g ∷ fs) e f p = by (answer-to st g) refl e p
            where
            by : (a : Maybe Nat) → answer-to st g ≡ a → others (one-more N t st g (S fs) a) ≡ [] → f ∈ (g ∷ fs) → Σ Nat λ w → answer-to st f ≡ just w
            by nothing  _ ()
            by (just w) h e (inl q) = w , subst (λ g → answer-to st g ≡ just w) q h
            by (just w) _ e (inr q) = answered-in fs e f q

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

        ----------------------------------------------------------------
        -- 3. Five

        private
          into-those : (p : Var n → Bool) (f : Var n → B) (ls : List (Var n)) (l : Var n) → p l ≡ true → Picked (l ∷ []) ls → f l ∈ those p f (groups t 1 ls)
          into-those p f (k ∷ ls) l y (inl (e , _)) = subst (λ b → f l ∈ choose b (f k ∷ those p f (groups t 1 ls)) (those p f (groups t 1 ls))) (sym (trans (cong p e) y)) (inl (cong f e))
          into-those p f (k ∷ ls) l y (inr q)       = chosen (f l ∈_) (p k) (λ _ → inr (into-those p f ls l y q)) (λ _ → into-those p f ls l y q)

          from-those : (p : Var n → Bool) (f : Var n → B) (ls : List (Var n)) {b : B} → b ∈ those p f (groups t 1 ls) → Σ (Var n) λ l → (p l ≡ true) × (f l ≡ b)
          from-those p f (k ∷ ls) {b} = chosen (λ gs → b ∈ gs → Σ (Var n) λ l → (p l ≡ true) × (f l ≡ b)) (p k) (λ { y (inl e) → k , y , e ; _ (inr q) → from-those p f ls q }) (λ _ → from-those p f ls)

          into-chosen : {b : Bool} {gs : List B} {f : B} → b ≡ true → f ∈ gs → f ∈ choose b gs []
          into-chosen refl q = q

          from-chosen : (b : Bool) {gs : List B} {f : B} → f ∈ choose b gs [] → (b ≡ true) × (f ∈ gs)
          from-chosen true  q = refl , q
          from-chosen false ()

          -- If each four of these five share something, the five are found.
          found-if : missing R ≡ [] → others (S C) ≡ [] → (i j k m l : Var n) → Picked (i ∷ j ∷ k ∷ m ∷ l ∷ []) ms → All-share (five l m k j i) → five l m k j i ∈ all-fives N t st
          found-if r o i j k m l p (a@(v , vm , vk , vj , vi) , b@(w , wl , wk , wj , wi) , c@(x , xl , xm , _) , e , f) =
            into-below t (from-i N t st) i (j ∷ k ∷ m ∷ l ∷ []) ms (near-if j i v vj vi , near-if k i v vk vi , near-if m i v vm vi , near-if l i w wl wi , tt)
              (λ is → into-below t (from-j N t st i) j (k ∷ m ∷ l ∷ []) is (near-if k j v vk vj , near-if m j v vm vj , near-if l j w wl wj , tt)
                λ js → into-below t (from-k N t st j i) k (m ∷ l ∷ []) js (near-if m k v vm vk , near-if l k w wl wk , tt)
                  λ ks q → into-chosen (fst (snd (only-if t N ms (four m k j i) a∈)))
                    (into-below t (from-m N t st k j i) m (l ∷ []) ks (near-if l m x xl xm , tt)
                      (λ ls q′ → into-chosen (yes a∈ a)
                        (into-those (with-fifth N t st m k j i) (λ l → five l m k j i) ls l (both-yes (yes b∈ b) (both-yes (yes c∈ c) (both-yes (yes e∈ e) (yes f∈ f)))) q′)) q)) p
            where
            all = i ∷ j ∷ k ∷ m ∷ l ∷ []
            a∈ = candidate r i j k m (fewer-picked _ all ms (inl (refl , inl (refl , inl (refl , inl (refl , tt))))) p) a
            b∈ = candidate r i j k l (fewer-picked _ all ms (inl (refl , inl (refl , inl (refl , inr (inl (refl , tt)))))) p) b
            c∈ = candidate r i j m l (fewer-picked _ all ms (inl (refl , inl (refl , inr (inl (refl , inl (refl , tt)))))) p) c
            e∈ = candidate r i k m l (fewer-picked _ all ms (inl (refl , inr (inl (refl , inl (refl , inl (refl , tt)))))) p) e
            f∈ = candidate r j k m l (fewer-picked _ all ms (inr (inl (refl , inl (refl , inl (refl , inl (refl , tt)))))) p) f
            yes : {g : Four n} → g ∈ C → Share g → shared-by st g ≡ true
            yes {g} g∈ h = let w , z = answered-in C o g g∈ in shared-if g w z h

          number-parts : (u : Nat) → verdict N t st ≡ number-is u → _
          number-parts u = decided-is S₁ (needed-fives C (all-fives N t st)) P R (S C) u

        -- Those that are found do.
        found-share : (f : Five n) → f ∈ all-fives N t st → All-share f
        found-share f p = newest (from-below t (from-i N t st) ms p)
          where
          Below : {d : Nat} → (Var n → Groups d (Var n) → List (Five n)) → List (Var n) → Set
          Below {d} g ms = Σ (Var n) λ i → Σ (List (Var n)) λ ks → ((is : List (Var n)) → Picked is ks → Picked (i ∷ is) ms) × (f ∈ g i (groups t d ks))
          the-fours : (l m k j i : Var n) → shared-by st (four m k j i) ≡ true → with-fifth N t st m k j i l ≡ true → All-share (five l m k j i)
          the-fours l m k j i a y = first (yes-both (shared-by st (four l k j i)) _ y)
            where
            third : (c : shared-by st (four l m j i) ≡ true) → (b : shared-by st (four l k j i) ≡ true) → (shared-by st (four l m k i) ≡ true) × (shared-by st (four l m k j) ≡ true) → All-share (five l m k j i)
            third c b (g , h) = really (four m k j i) a , really (four l k j i) b , really (four l m j i) c , really (four l m k i) g , really (four l m k j) h
            second : shared-by st (four l k j i) ≡ true → (shared-by st (four l m j i) ≡ true) × (choose (shared-by st (four l m k i)) (shared-by st (four l m k j)) false ≡ true) → All-share (five l m k j i)
            second b (c , y) = third c b (yes-both (shared-by st (four l m k i)) _ y)
            first : (shared-by st (four l k j i) ≡ true) × (choose (shared-by st (four l m j i)) (choose (shared-by st (four l m k i)) (shared-by st (four l m k j)) false) false ≡ true) → All-share (five l m k j i)
            first (b , y) = second b (yes-both (shared-by st (four l m j i)) _ y)
          last : (k j i m : Var n) (ls : List (Var n)) → (shared-by st (four m k j i) ≡ true) × (f ∈ those (with-fifth N t st m k j i) (λ l → five l m k j i) (groups t 1 ls)) → All-share f
          last k j i m ls (a , q) = by (from-those (with-fifth N t st m k j i) (λ l → five l m k j i) ls q)
            where
            by : (Σ (Var n) λ l → (with-fifth N t st m k j i l ≡ true) × (five l m k j i ≡ f)) → All-share f
            by (l , y , e) = subst All-share e (the-fours l m k j i a y)
          fourth : (k j i : Var n) {ms : List (Var n)} → Below (from-m N t st k j i) ms → All-share f
          fourth k j i (m , ls , _ , q) = last k j i m ls (from-chosen (shared-by st (four m k j i)) q)
          third : (j i : Var n) {ms : List (Var n)} → Below (from-k N t st j i) ms → All-share f
          third j i (k , ks , _ , q) = fourth k j i (from-below t (from-m N t st k j i) ks (snd (from-chosen (some-in N t (triple k j i)) q)))
          next : (i : Var n) {ms : List (Var n)} → Below (from-j N t st i) ms → All-share f
          next i (j , js , _ , q) = third j i (from-below t (from-k N t st j i) js q)
          newest : Below (from-i N t st) ms → All-share f
          newest (i , is , _ , q) = next i (from-below t (from-j N t st i) is q)

        five-right : (f : Five n) (fs : List (Five n)) → verdict N t st ≡ five-share f fs → All-share f
        five-right f fs e = found-share f (named-is S₁ C (all-fives N t st) P R (S C) e)

        -- A number is a certificate for each five members.
        each-five : (u : Nat) → verdict N t st ≡ number-is u → (i j k m l : Var n) → Picked (i ∷ j ∷ k ∷ m ∷ l ∷ []) ms → One-is-empty i j k m l
        each-five u e i j k m l p = by (of (four m k j i)) (of (four l k j i)) (of (four l m j i)) (of (four l m k i)) (of (four l m k j))
          where
          of : (f : Four n) → (asked₄ f ≡ 0) ⊎ Share f
          of f = from (none-or-some (of-four xs f))
            where
            from : _ → (asked₄ f ≡ 0) ⊎ Share f
            from (inl z)       = inl z
            from (inr (v , h)) = inr (v , fst (parts f v) h)
          none = fst (number-parts u e)
          r    = fst (snd (snd (number-parts u e)))
          o    = fst (snd (snd (snd (number-parts u e))))
          needed : (cs : List (Four n)) (f : Four n) → f ∈ cs → (gs : List (Five n)) → needed-fives cs gs ≡ [] → gs ≡ []
          needed []      f () gs h
          needed (_ ∷ _) f _  gs h = h
          by : _ → _ → _ → _ → _ → One-is-empty i j k m l
          by (inl z) _       _       _       _       = inl z
          by (inr _) (inl z) _       _       _       = inr (inl z)
          by (inr _) (inr _) (inl z) _       _       = inr (inr (inl z))
          by (inr _) (inr _) (inr _) (inl z) _       = inr (inr (inr (inl z)))
          by (inr _) (inr _) (inr _) (inr _) (inl z) = inr (inr (inr (inr z)))
          by (inr a) (inr b) (inr c) (inr f) (inr g) = ⊥-elim (not-in-none {a = five l m k j i} (subst (five l m k j i ∈_)
            (needed C (four m k j i) (candidate r i j k m (fewer-picked _ (i ∷ j ∷ k ∷ m ∷ l ∷ []) ms (inl (refl , inl (refl , inl (refl , inl (refl , tt))))) p) a) (all-fives N t st) none)
            (found-if r o i j k m l p (a , b , c , f , g))))

        -- So a tuple in five members prevents any number.
        never-in-five : (u : Nat) → verdict N t st ≡ number-is u → (i j k m l : Var n) → Picked (i ∷ j ∷ k ∷ m ∷ l ∷ []) ms → (v : A) → All-in (λ i → Shows (at xs i) v) (i ∷ j ∷ k ∷ m ∷ l ∷ []) → ⊥
        never-in-five u e i j k m l p v (si , sj , sk , sm , sl , _) = by (each-five u e i j k m l p)
          where
          not-empty : (f : Four n) → In-four xs f v → asked₄ f ≡ 0 → ⊥
          not-empty f h z = shows-nothing (of-four xs f) z v (snd (parts f v) h)
          by : One-is-empty i j k m l → ⊥
          by (inl z)                   = not-empty (four m k j i) (sm , sk , sj , si) z
          by (inr (inl z))             = not-empty (four l k j i) (sl , sk , sj , si) z
          by (inr (inr (inl z)))       = not-empty (four l m j i) (sl , sm , sj , si) z
          by (inr (inr (inr (inl z)))) = not-empty (four l m k i) (sl , sm , sk , si) z
          by (inr (inr (inr (inr z)))) = not-empty (four l m k j) (sl , sm , sk , sj) z

        ----------------------------------------------------------------
        -- 4. The number and the limits

        module _ (us : List A) (U : Listing d (Some xs) us) where

          private
            sums-are : missing P ≡ [] → missing R ≡ [] → (S₁ + amount R ≡ singles xs + triples xs) × (amount P ≡ pairs xs)
            sums-are p r = both (singles-are xs) (trans (read-right xs t s (triples-in G) r) (triples-total xs t s)) , trans (read-right xs t s (pairs-in G) p) (pairs-total xs t s)

          verdict-right : (u : Nat) → verdict N t st ≡ number-is u → size us ≡ u
          verdict-right u e = by (number-parts u e)
            where
            by : _ → size us ≡ u
            by (_ , p , r , o , h) = trans (sym (taken-back (size us) (amount P + total (S C)) (S₁ + amount R)
              (trans (cong (size us +_) (both (snd (sums-are p r)) (trans (exact-sum C o) (candidates-total r))))
                (trans (sym (+-assoc (size us) (pairs xs) (fours xs)))
                  (trans (sym (exact₅ xs us U (λ v → thin-if xs v λ i j k m l q a → never-in-five u e i j k m l q v a))) (sym (fst (sums-are p r)))))))) h

          -- Whatever is lacking, and however many members a tuple is in
          at-least-right : at-least N t st ≤ size us
          at-least-right = by P R refl refl
            where
            by : (P′ R′ : Reading n) → P ≡ P′ → R ≡ R′ → lower S₁ P′ R′ (total (S C)) ≤ size us
            by (reading _ (_ ∷ _)) _                   _ _ = tt
            by (reading _ [])      (reading _ (_ ∷ _)) _ _ = tt
            by (reading p [])      (reading r [])      e f = difference-least (S₁ + r) (p + total (S C)) (size us)
              (subst (_≤ (p + total (S C)) + size us) (trans (sym (fst sums)) (cong (λ R → S₁ + amount R) f))
                (≤-trans (singles xs + triples xs) ((size us + pairs xs) + fours xs) ((p + total (S C)) + size us) (never-below xs us U)
                  (subst (_≤ (p + total (S C)) + size us) (trans (+-comm (pairs xs + fours xs) (size us)) (sym (+-assoc (size us) (pairs xs) (fours xs))))
                    (+-mono (pairs xs + fours xs) (p + total (S C)) (size us) (size us)
                      (+-mono (pairs xs) p (fours xs) (total (S C)) (reflexive (trans (sym (snd sums)) (cong amount e)))
                        (subst (_≤ total (S C)) (candidates-total (cong missing f)) (never-low C (λ _ q → q)))) (≤-refl (size us))))))
              where sums = sums-are (cong missing e) (cong missing f)

          -- Safe limits stay safe.
          closed-inside : (k : Limits) → Inside k (size us) → Inside (closed-by (verdict N t st) (at-least N t st) k) (size us)
          closed-inside k h = by (verdict N t st) refl
            where
            raised : Inside (from-to (larger (lowest k) (at-least N t st)) (highest k)) (size us)
            raised = larger-below (lowest k) (at-least N t st) (size us) (fst h) at-least-right , snd h
            by : (v : Verdict n) → verdict N t st ≡ v → Inside (closed-by v (at-least N t st) k) (size us)
            by (number-is u)    e = subst (λ w → Inside (from-to w w) (size us)) (verdict-right u e) (≤-refl (size us) , ≤-refl (size us))
            by (five-share _ _) _ = raised
            by (lacking _ _)    _ = raised
            by (lacking₄ _ _)   _ = raised

        ----------------------------------------------------------------
        -- 5. When all questions have answers

        with-answers : AllHave meet number xs N t (pairs-in G) → AllHave meet number xs N t (triples-in G) → others (S C) ≡ [] →
                       (Σ Nat λ u → verdict N t st ≡ number-is u) ⊎ (Σ (Five n) λ f → Σ (List (Five n)) λ fs → verdict N t st ≡ five-share f fs)
        with-answers p r = by (needed-fives C (all-fives N t st)) P R (S C) (all-read xs t _ p) (all-read xs t _ r)
          where
          by : (fs : List (Five n)) (P R : Reading n) (Q : Sum₄ n) → missing P ≡ [] → missing R ≡ [] → others Q ≡ [] →
               (Σ Nat λ u → decided S₁ fs P R Q ≡ number-is u) ⊎ (Σ (Five n) λ f → Σ (List (Five n)) λ gs → decided S₁ fs P R Q ≡ five-share f gs)
          by (f ∷ fs) _                   _                   _                _  _  _  = inr (f , fs , refl)
          by []       (reading _ [])      (reading _ [])      (sum₄ _ [])      _  _  _  = inl (_ , refl)
          by []       (reading _ (_ ∷ _)) _                   _                () _  _
          by []       (reading _ [])      (reading _ (_ ∷ _)) _                _  () _
          by []       (reading _ [])      (reading _ [])      (sum₄ _ (_ ∷ _)) _  _  ()

------------------------------------------------------------------------
-- 6. CA27F's blocks, with fours that are solved

module _ {j n : Nat} (as : Family (Block j) n) where
  private
    module F = Fifths (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right
    module T = Two (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right
    module E = Finish (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right
    N = each tuples as

  -- Any fours may be solved, in any number.
  solved-sound : (fs : List (Four n)) → F.Sound₄ as (solve-all as fs)
  solved-sound []                    = tt
  solved-sound (four a b c e ∷ fs) = refl , solved-sound fs

  module _ (fs : List (Four n)) (t : Ledger n) (s : T.Sound as t) (us : List (Val j)) (U : Lists (D.Some as) us) where
    private st = solve-all as fs

    union-right : (u : Nat) → verdict N t st ≡ number-is u → size us ≡ u
    union-right = F.verdict-right as st (solved-sound fs) t s us U

    union-at-least : at-least N t st ≤ size us
    union-at-least = F.at-least-right as st (solved-sound fs) t s us U

    union-inside : (k : Limits) → E.Inside k (size us) → E.Inside (closed-by (verdict N t st) (at-least N t st) k) (size us)
    union-inside = F.closed-inside as st (solved-sound fs) t s us U

  -- If the candidates themselves are solved, none is lacking.
  private
    same-var-itself : (n : Nat) (a : Var n) → same-var n a a ≡ true
    same-var-itself (suc n) (inl _) = refl
    same-var-itself (suc n) (inr a) = same-var-itself n a

    same-four-itself : (f : Four n) → same-four f f ≡ true
    same-four-itself (four a b c e) rewrite same-var-itself n a | same-var-itself n b | same-var-itself n c = same-var-itself n e

    has-answer : (fs : List (Four n)) (f : Four n) → f ∈ fs → Σ Nat λ w → answer-to (solve-all as fs) f ≡ just w
    has-answer []       f ()
    has-answer (g ∷ fs) f p = by (same-four f g) refl p
      where
      by : (b : Bool) → same-four f g ≡ b → f ∈ (g ∷ fs) → Σ Nat λ w → choose b (just (tuples (together as g))) (answer-to (solve-all as fs) f) ≡ just w
      by true  _ _       = _ , refl
      by false z (inl e) = ⊥-elim (no (trans (sym (trans (cong (same-four f) e) (same-four-itself f))) z))
      by false _ (inr q) = has-answer fs f q

  none-lacking : (t : Ledger n) (cs fs : List (Four n)) → ((f : Four n) → f ∈ fs → f ∈ cs) → others (add-up N t (solve-all as cs) fs) ≡ []
  none-lacking t cs []       h = refl
  none-lacking t cs (f ∷ fs) h = by (answer-to (solve-all as cs) f) (has-answer cs f (h f (inl refl)))
    where
    by : (a : Maybe Nat) → (Σ Nat λ w → a ≡ just w) → others (one-more N t (solve-all as cs) f (add-up N t (solve-all as cs) fs) a) ≡ []
    by (just _) _        = none-lacking t cs fs (λ g p → h g (inr p))
    by nothing  (_ , ())

  complete : (t : Ledger n) (s : T.Sound as t) → let G = all-groups t ; st = solve-all as (uncovered-in N t G) in
             AllHave joint tuples as N t (pairs-in G) → AllHave joint tuples as N t (triples-in G) →
             (Σ Nat λ u → verdict N t st ≡ number-is u) ⊎ (Σ (Five n) λ f → Σ (List (Five n)) λ fs → verdict N t st ≡ five-share f fs)
  complete t s p r = F.with-answers as (solve-all as C) (solved-sound C) t s p r (none-lacking t C C (λ _ q → q))
    where C = uncovered-in N t (all-groups t)
