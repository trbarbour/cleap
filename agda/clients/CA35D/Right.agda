{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35D, the theorems, for members that each show finitely many things, and then for CA27F's blocks.
--
-- * If the verdict for a sound ledger is a number, each four members have three that share nothing, and it is the number of the
--   union.
-- * Four that are named really stop it: each three of them share something. So no more solves can help.
-- * If each four members have three that share nothing, an answer to each question that is needed gives a number.
-- * Wherever CA34H's verdict is a number, this one is the same number. That holds for any ledger.

module CA35D.Right where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Bag using (Discrete ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA13D.Arithmetic using (choose ; +-zero ; +-comm)
open import CA13H.Language using (Val ; Var ; _⇔_)
open import CA15C.Finite using (size ; val-discrete)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA28P.Lists using (Listing)
open import CA29D.Exact using () renaming (module General to Pairs)
open import CA29D.Forest using (Family ; at ; module Sums)
import CA29D.OfBlocks as D
open import CA30E.Grow using (each ; everyone)
open import CA30E.Orders using (at-each ; at-everyone)
open import CA30R.Ledger
open import CA30R.Spend using (Question ; pair ; triple)
open import CA31D.Right using () renaming (module Tight to Two)
open import CA31E.Resume using (unasked)
open import CA31F.Right using (module Kept)
open import CA31P.Hints using (Hints)
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA32E.Apart using (Way)
open import CA32E.Right using (AllHave ; zeros ; zeros-empty)
open import CA32P.Escape using (answer ; known)
open import CA32P.Right using (module Finish)
open import CA32R.Combined
open import CA32R.Right using (union-around)
open import CA33D.Classes using (is-zero ; Reading ; reading ; amount ; missing ; read ; one-more-read ; all-singles)
open import CA33D.Fourth renaming (module General to Fourth)
open import CA33D.Right using (module Decides ; known-after)
import CA34H.Cliques as Old
open import CA34H.Cliques using (apart ; near ; groups ; ends ; names ; fours-in)
open import CA34H.Right using (module Certain)
open import CA35D.Triples

private variable
  A B : Set
  d m n : Nat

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

  same-family : (xs ys : Family A n) → ((i : Var n) → at xs i ≡ at ys i) → xs ≡ ys
  same-family {n = zero}  _        _        h = refl
  same-family {n = suc n} (xs , x) (ys , y) h = pairwise (same-family xs ys (λ i → h (inr i))) (h (inl tt))
    where
    pairwise : {xs ys : Family _ n} {x y : _} → xs ≡ ys → x ≡ y → (xs , x) ≡ (ys , y)
    pairwise refl refl = refl

  in-++ˡ : (xs ys : List A) {a : A} → a ∈ xs → a ∈ (xs ++ ys)
  in-++ˡ (x ∷ xs) ys (inl e) = inl e
  in-++ˡ (x ∷ xs) ys (inr m) = inr (in-++ˡ xs ys m)

  in-++ʳ : (xs ys : List A) {a : A} → a ∈ ys → a ∈ (xs ++ ys)
  in-++ʳ []       ys m = m
  in-++ʳ (x ∷ xs) ys m = inr (in-++ʳ xs ys m)

  ++-either : (xs ys : List A) {a : A} → a ∈ (xs ++ ys) → (a ∈ xs) ⊎ (a ∈ ys)
  ++-either []       ys m       = inr m
  ++-either (x ∷ xs) ys (inl e) = inl (inl e)
  ++-either (x ∷ xs) ys (inr m) = by (++-either xs ys m)
    where
    by : (_ ∈ xs) ⊎ (_ ∈ ys) → (_ ∈ (x ∷ xs)) ⊎ (_ ∈ ys)
    by (inl k) = inl (inr k)
    by (inr k) = inr k

  -- Both halves of a test, and its two outcomes
  yes-both : (a b : Bool) → choose a b false ≡ true → (a ≡ true) × (b ≡ true)
  yes-both true  b e = refl , e
  yes-both false b ()

  both-yes : {a b : Bool} → a ≡ true → b ≡ true → choose a b false ≡ true
  both-yes refl refl = refl

------------------------------------------------------------------------
-- 1. Some members of a list, in its order

Picked : List A → List A → Set
Picked []       ms       = ⊤
Picked (i ∷ is) []       = ⊥
Picked (i ∷ is) (m ∷ ms) = ((m ≡ i) × Picked is ms) ⊎ Picked (i ∷ is) ms

All-in : (A → Set) → List A → Set
All-in P []       = ⊤
All-in P (i ∷ is) = P i × All-in P is

-- One of them less
later : {i : A} (is ms : List A) → Picked (i ∷ is) ms → Picked is ms
later []       _        p             = tt
later (j ∷ is) (m ∷ ms) (inl (_ , p)) = inr p
later (j ∷ is) (m ∷ ms) (inr p)       = inr (later (j ∷ is) ms p)

still-first : {i : A} (is js ms : List A) → ((ks : List A) → Picked is ks → Picked js ks) → Picked (i ∷ is) ms → Picked (i ∷ js) ms
still-first is js (m ∷ ms) h (inl (e , p)) = inl (e , h ms p)
still-first is js (m ∷ ms) h (inr p)       = inr (still-first is js ms h p)

module _ (t : Ledger n) where

  private
    -- Neighbours are found among the neighbours.
    in-near : (i : Var n) (is ms : List (Var n)) → All-in (λ k → apart t k i ≡ false) is → Picked is ms → Picked is (near t i ms)
    in-near i []       ms       _        p = tt
    in-near i (j ∷ is) (m ∷ ms) (u , us) p = by (apart t m i) refl p
      where
      by : (b : Bool) → apart t m i ≡ b → ((m ≡ j) × Picked is ms) ⊎ Picked (j ∷ is) ms → Picked (j ∷ is) (choose b (near t i ms) (m ∷ near t i ms))
      by true  z (inl (e , _)) = ⊥-elim (not-both (trans (sym z) (trans (cong (λ m → apart t m i) e) u)))
        where
        not-both : true ≡ false → ⊥
        not-both ()
      by true  _ (inr q)       = in-near i (j ∷ is) ms (u , us) q
      by false _ (inl (e , q)) = inl (e , in-near i is ms us q)
      by false _ (inr q)       = inr (in-near i (j ∷ is) ms (u , us) q)

    near-picked : (i : Var n) (is ms : List (Var n)) → Picked is (near t i ms) → Picked is ms
    near-picked i []       ms       p = tt
    near-picked i (j ∷ is) (m ∷ ms) p = by (apart t m i) p
      where
      by : (b : Bool) → Picked (j ∷ is) (choose b (near t i ms) (m ∷ near t i ms)) → Picked (j ∷ is) (m ∷ ms)
      by true  q             = inr (near-picked i (j ∷ is) ms q)
      by false (inl (e , q)) = inl (e , near-picked i is ms q)
      by false (inr q)       = inr (near-picked i (j ∷ is) ms q)
    near-picked i (j ∷ is) []       ()

  into-ends : (f : Var n → B) (ms : List (Var n)) (m : Var n) → Picked (m ∷ []) ms → f m ∈ ends f (groups t (suc d) ms)
  into-ends         f (k ∷ ms) m (inl (e , _)) = inl (cong f e)
  into-ends {d = d} f (k ∷ ms) m (inr p)       = inr (into-ends {d = d} f ms m p)

  into-below : (f : Var n → Groups d (Var n) → List B) (i : Var n) (is ms : List (Var n)) {b : B} → All-in (λ k → apart t k i ≡ false) is →
               ((ks : List (Var n)) → Picked is ks → b ∈ f i (groups t d ks)) → Picked (i ∷ is) ms → b ∈ below f (groups t (suc d) ms)
  into-below f i is (m ∷ ms) {b} us h (inl (e , p)) = in-++ˡ (f m _) _ (subst (λ m → b ∈ f m (groups t _ (near t m ms))) (sym e) (h (near t i ms) (in-near i is ms us p)))
  into-below f i is (m ∷ ms)     us h (inr p)       = in-++ʳ (f m _) _ (into-below f i is ms us h p)

  from-below : (f : Var n → Groups d (Var n) → List B) (ms : List (Var n)) {b : B} → b ∈ below f (groups t (suc d) ms) →
               Σ (Var n) λ i → Σ (List (Var n)) λ ks → ((is : List (Var n)) → Picked is ks → Picked (i ∷ is) ms) × (b ∈ f i (groups t d ks))
  from-below {d = d} f (i ∷ ms) {b} p = by (++-either (f i (groups t d (near t i ms))) (below f (groups t (suc d) ms)) p)
    where
    by : _ → Σ (Var n) λ i′ → Σ (List (Var n)) λ ks → ((is : List (Var n)) → Picked is ks → Picked (i′ ∷ is) (i ∷ ms)) × (b ∈ f i′ (groups t d ks))
    by (inl q) = i , near t i ms , (λ is r → inl (refl , near-picked i is ms r)) , q
    by (inr q) = let i′ , ks , h , r = from-below f ms q in i′ , ks , (λ is s → inr (h is s)) , r

  private
    into-those : (p : Var n → Bool) (f : Var n → B) (ms : List (Var n)) (m : Var n) → p m ≡ true → Picked (m ∷ []) ms → f m ∈ those p f (groups t 1 ms)
    into-those p f (k ∷ ms) m y (inl (e , _)) = subst (λ b → f m ∈ choose b (f k ∷ those p f (groups t 1 ms)) (those p f (groups t 1 ms))) (sym (trans (cong p e) y)) (inl (cong f e))
    into-those p f (k ∷ ms) m y (inr q)       = by (p k)
      where
      by : (b : Bool) → f m ∈ choose b (f k ∷ those p f (groups t 1 ms)) (those p f (groups t 1 ms))
      by true  = inr (into-those p f ms m y q)
      by false = into-those p f ms m y q

    from-those : (p : Var n → Bool) (f : Var n → B) (ms : List (Var n)) {b : B} → b ∈ those p f (groups t 1 ms) → Σ (Var n) λ m → (p m ≡ true) × (Picked (m ∷ []) ms × (f m ≡ b))
    from-those p f (k ∷ ms) {b} = by (p k) refl
      where
      by : (c : Bool) → p k ≡ c → b ∈ choose c (f k ∷ those p f (groups t 1 ms)) (those p f (groups t 1 ms)) → Σ (Var n) λ m → (p m ≡ true) × (Picked (m ∷ []) (k ∷ ms) × (f m ≡ b))
      by true  y (inl e) = k , y , inl (refl , tt) , e
      by true  _ (inr q) = let m , y , r , e = from-those p f ms q in m , y , inr r , e
      by false _ q       = let m , y , r , e = from-those p f ms q in m , y , inr r , e

  ----------------------------------------------------------------------
  -- 2. The triples that are read, and the four that are named

  triple-read : (i j k : Var n) (ms : List (Var n)) → (apart t j i ≡ false) × (apart t k i ≡ false) → apart t k j ≡ false → Picked (i ∷ j ∷ k ∷ []) ms → triple k j i ∈ triples-in (groups t 4 ms)
  triple-read i j k ms (ji , ki) kj = into-below _ i (j ∷ k ∷ []) ms (ji , ki , tt) λ is → into-below _ j (k ∷ []) is (kj , tt) λ js → into-ends {d = 1} (λ k → triple k j i) js k

  module _ (ns : Family Nat n) where

    -- The ledger knows that each three of them share something.
    EachThree : (m k j i : Var n) → Set
    EachThree m k j i = (some-in ns t (triple k j i) ≡ true) × ((some-in ns t (triple m j i) ≡ true) × ((some-in ns t (triple m k i) ≡ true) × (some-in ns t (triple m k j) ≡ true)))

    named-if : (i j k m : Var n) (ms : List (Var n)) → (apart t j i ≡ false) × ((apart t k i ≡ false) × (apart t m i ≡ false)) → (apart t k j ≡ false) × (apart t m j ≡ false) → apart t m k ≡ false →
               EachThree m k j i → Picked (i ∷ j ∷ k ∷ m ∷ []) ms → four m k j i ∈ uncovered-in ns t (groups t 4 ms)
    named-if i j k m ms (ji , ki , mi) (kj , mj) mk (a , b , c , e) =
      into-below _ i (j ∷ k ∷ m ∷ []) ms (ji , ki , mi , tt) λ is → into-below _ j (k ∷ m ∷ []) is (kj , mj , tt) λ js → into-below _ k (m ∷ []) js (mk , tt) λ ks p →
        subst (λ w → four m k j i ∈ choose w (those (with-first ns t k j i) (λ m → four m k j i) (groups t 1 ks)) []) (sym a)
          (into-those (with-first ns t k j i) (λ m → four m k j i) ks m (both-yes b (both-yes c e)) p)

    Named : List (Var n) → Four n → Set
    Named ms (four m k j i) = Picked (i ∷ j ∷ k ∷ m ∷ []) ms × EachThree m k j i

    only-if : (ms : List (Var n)) (f : Four n) → f ∈ uncovered-in ns t (groups t 4 ms) → Named ms f
    only-if ms f p =
      let i , is , hi , p₁ = from-below _ ms p
          j , js , hj , p₂ = from-below _ is p₁
          k , ks , hk , p₃ = from-below _ js p₂
          a , p₄ = chosen (some-in ns t (triple k j i)) p₃
          m , y , q , e = from-those (with-first ns t k j i) (λ m → four m k j i) ks p₄
          b , r = yes-both (some-in ns t (triple m j i)) _ y
      in subst (Named ms) e (hi _ (hj _ (hk _ q)) , a , b , yes-both (some-in ns t (triple m k i)) _ r)
      where
      chosen : (b : Bool) {xs : List (Four n)} → f ∈ choose b xs [] → (b ≡ true) × (f ∈ xs)
      chosen true  q = refl , q
      chosen false ()

------------------------------------------------------------------------
-- 3. No four are named that CA34H's test wouldn't name. So its numbers stay.

module _ (ns : Family Nat n) (t : Ledger n) where

  private
    nothing-in : (xs : List A) → ((a : A) → a ∈ xs → ⊥) → xs ≡ []
    nothing-in []       h = refl
    nothing-in (x ∷ xs) h = ⊥-elim (h x (inl refl))

    fewer-below : {f g : Var n → Groups d (Var n) → List B} → ((i : Var n) (h : Groups d (Var n)) (b : B) → b ∈ f i h → b ∈ g i h) → (hs : Groups (suc d) (Var n)) (b : B) → b ∈ below f hs → b ∈ below g hs
    fewer-below {f = f} {g} h ((i , x) ∷ hs) b p = by (++-either (f i x) (below f hs) p)
      where
      by : (b ∈ f i x) ⊎ (b ∈ below f hs) → b ∈ (g i x ++ below g hs)
      by (inl q) = in-++ˡ (g i x) _ (h i x b q)
      by (inr q) = in-++ʳ (g i x) _ (fewer-below h hs b q)

    fewer-those : (p : Var n → Bool) (f : Var n → B) (hs : Groups 1 (Var n)) (b : B) → b ∈ those p f hs → b ∈ ends f hs
    fewer-those p f ((m , _) ∷ hs) b = by (p m)
      where
      by : (c : Bool) → b ∈ choose c (f m ∷ those p f hs) (those p f hs) → b ∈ (f m ∷ ends f hs)
      by true  (inl e) = inl e
      by true  (inr q) = inr (fewer-those p f hs b q)
      by false q       = inr (fewer-those p f hs b q)

  fewer-named : (g : Groups 4 (Var n)) (f : Four n) → f ∈ uncovered-in ns t g → f ∈ fours-in g
  fewer-named = fewer-below λ i → fewer-below λ j → fewer-below λ k ms f → by i j k ms f (some-in ns t (triple k j i))
    where
    by : (i j k : Var n) (ms : Groups 1 (Var n)) (f : Four n) (b : Bool) → f ∈ choose b (those (with-first ns t k j i) (λ m → four m k j i) ms) [] → f ∈ ends (λ m → four m k j i) ms
    by i j k ms f true  p = fewer-those (with-first ns t k j i) (λ m → four m k j i) ms f p
    by i j k ms f false ()

  -- For any ledger, sound or not
  suffices : (u : Nat) → Old.verdict ns t ≡ number-is u → verdict ns t ≡ number-is u
  suffices u e = by (fours-in (all-groups t)) (uncovered-in ns t (all-groups t)) (read ns t (pairs-in (all-groups t))) (read ns t (triples-in (all-groups t))) (λ o → nothing-in (uncovered-in ns t (all-groups t)) λ f p → none {f} (subst (f ∈_) o (fewer-named (all-groups t) f p))) e
    where
    none : {a : Four n} → a ∈ [] → ⊥
    none ()
    by : (fs gs : List (Four n)) (P R : Reading n) → (fs ≡ [] → gs ≡ []) → decided (all-singles ns) fs P R ≡ number-is u → decided (all-singles ns) gs P R ≡ number-is u
    by []       gs P                   R                   h e = trans (cong (λ gs → decided (all-singles ns) gs P R) (h refl)) e
    by (_ ∷ _)  gs _                   _                   h ()

------------------------------------------------------------------------

module Covering {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
                (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
                (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Sums meet number using (singles)
  open Pairs d Shows listed meet meet-exact number number-right using (Some)
  open Kept d Shows listed meet meet-exact number number-right using (fewer)
  open Two d Shows listed meet meet-exact number number-right using (Sound)
  open Finish d Shows listed meet meet-exact number number-right using (Inside ; known-right)
  open Fourth d Shows listed meet meet-exact number number-right using (Thin ; thin-exact)
  open Decides d Shows listed meet meet-exact number number-right using (read-right ; all-read)
  open Certain d Shows listed meet meet-exact number number-right using (Few ; few-thin ; apart-empty ; pairs-total ; triples-total)

  private
    into : (x y : X) (v : A) → Shows x v → Shows y v → Shows (meet x y) v
    into x y v p q = snd (meet-exact x y v) (p , q)

    shows-nothing : (x : X) → number x ≡ 0 → (v : A) → Shows x v → ⊥
    shows-nothing x e v p = none (fst (listed x)) (trans (number-right x (fst (listed x)) (snd (listed x))) e) (snd (snd (snd (listed x)) v) p)
      where
      none : (xs : List A) → size xs ≡ 0 → v ∈ xs → ⊥
      none []       _  ()
      none (x ∷ xs) () _

  module _ {n : Nat} (xs : Family X n) where
    private
      N     = each number xs
      asked = answer meet number xs

    -- What the theorem needs: each four members, the newest first, have three that share nothing. Two that share nothing are enough
    -- for that (`pair-enough`).
    Covered : Set
    Covered = (i j k m : Var n) → Picked (i ∷ j ∷ k ∷ m ∷ []) (names (everyone n)) →
              (asked (triple k j i) ≡ 0) ⊎ ((asked (triple m j i) ≡ 0) ⊎ ((asked (triple m k i) ≡ 0) ⊎ (asked (triple m k j) ≡ 0)))

    ------------------------------------------------------------------
    -- 4. So no tuple is in four members.

    private
      few-from : (k : Nat) (ms : List (Var n)) (v : A) → ((is : List (Var n)) → size is ≡ k → Picked is ms → All-in (λ i → Shows (at xs i) v) is → ⊥) → Few xs k ms v
      few-from zero    ms       v h = h [] refl tt tt
      few-from (suc k) []       v h = tt
      few-from (suc k) (i ∷ ms) v h = (λ s → few-from k ms v λ is e p a → h (i ∷ is) (cong suc e) (inl (refl , p)) (s , a)) , few-from (suc k) ms v older
        where
        older : (is : List (Var n)) → size is ≡ suc k → Picked is ms → All-in (λ i → Shows (at xs i) v) is → ⊥
        older []       ()
        older (j ∷ is) e p a = h (j ∷ is) e (inr p) a

      everyone-is : each (at xs) (everyone n) ≡ xs
      everyone-is = same-family (each (at xs) (everyone n)) xs λ i → trans (at-each (at xs) (everyone n) i) (cong (at xs) (at-everyone n i))

      in-three : (a b c : Var n) (v : A) → Shows (at xs a) v → Shows (at xs b) v → Shows (at xs c) v → asked (triple a b c) ≡ 0 → ⊥
      in-three a b c v p q r e = shows-nothing _ e v (into _ (at xs c) v (into (at xs a) (at xs b) v p q) r)

    covered-thin : Covered → (v : A) → Thin xs v
    covered-thin h v = subst (λ ys → Thin ys v) everyone-is (few-thin xs (everyone n) v (few-from 4 (names (everyone n)) v four-of))
      where
      four-of : (is : List (Var n)) → size is ≡ 4 → Picked is (names (everyone n)) → All-in (λ i → Shows (at xs i) v) is → ⊥
      four-of (i ∷ j ∷ k ∷ m ∷ []) _ p (si , sj , sk , sm , _) = by (h i j k m p)
        where
        by : _ → ⊥
        by (inl z)             = in-three k j i v sk sj si z
        by (inr (inl z))       = in-three m j i v sm sj si z
        by (inr (inr (inl z))) = in-three m k i v sm sk si z
        by (inr (inr (inr z))) = in-three m k j v sm sk sj z
      four-of [] ()
      four-of (_ ∷ []) ()
      four-of (_ ∷ _ ∷ []) ()
      four-of (_ ∷ _ ∷ _ ∷ []) ()
      four-of (_ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _) ()

    module _ (t : Ledger n) (s : Sound xs t) where

      ----------------------------------------------------------------
      -- 5. What the ledger knows of three

      private
        is-none : (a : Nat) → is-zero a ≡ true → a ≡ 0
        is-none zero    _ = refl
        is-none (suc a) ()

        -- Known to share something: they do.
        really : (q : Question n) → some-in N t q ≡ true → asked q ≡ 0 → ⊥
        really q e z = by (unasked N t q) refl e
          where
          by : (b : Bool) → unasked N t q ≡ b → choose b false (choose (is-zero (known N t q)) false true) ≡ true → ⊥
          by true  _ ()
          by false u f = no (subst (λ a → choose (is-zero a) false true ≡ true) (trans (known-right xs t q s u) z) f)
            where
            no : false ≡ true → ⊥
            no ()

        -- Answered, and not known to share something: they share nothing.
        nothing-shared : (q : Question n) → unasked N t q ≡ false → some-in N t q ≡ false → asked q ≡ 0
        nothing-shared q u e = trans (sym (known-right xs t q s u)) (is-none _ (by (is-zero (known N t q)) (trans (sym (cong (λ b → choose b false (choose (is-zero (known N t q)) false true)) u)) e)))
          where
          by : (b : Bool) → choose b false true ≡ false → b ≡ true
          by true  _ = refl
          by false ()

        none-asked : (qs : List (Question n)) → missing (read N t qs) ≡ [] → (q : Question n) → q ∈ qs → unasked N t q ≡ false
        none-asked []       e q ()
        none-asked (p ∷ qs) e q k = by (unasked N t p) refl e k
          where
          by : (b : Bool) → unasked N t p ≡ b → missing (one-more-read N t p (read N t qs) b) ≡ [] → q ∈ (p ∷ qs) → unasked N t q ≡ false
          by true  _ ()
          by false u e (inl h) = subst (λ p → unasked N t p ≡ false) h u
          by false _ e (inr h) = none-asked qs e q h

        no-more : (a : Nat) → a ≤ 0 → a ≡ 0
        no-more zero    _ = refl
        no-more (suc a) ()

        inside-empty : (x y : X) → ((v : A) → Shows x v → Shows y v) → number y ≡ 0 → number x ≡ 0
        inside-empty x y h e = no-more (number x) (subst (number x ≤_) e (fewer x y h))

      -- Two that share nothing are enough for three.
      pair-enough : (a b c : Var n) → (apart t a b ≡ true) ⊎ ((apart t a c ≡ true) ⊎ (apart t b c ≡ true)) → asked (triple a b c) ≡ 0
      pair-enough a b c (inl z)       = inside-empty _ (meet (at xs a) (at xs b)) (λ v p → fst (fst (meet-exact _ _ v) p)) (apart-empty xs t s a b z)
      pair-enough a b c (inr (inl z)) = inside-empty _ (meet (at xs a) (at xs c)) (λ v p → let q , r = fst (meet-exact _ _ v) p in into _ _ v (fst (fst (meet-exact _ _ v) q)) r) (apart-empty xs t s a c z)
      pair-enough a b c (inr (inr z)) = inside-empty _ (meet (at xs b) (at xs c)) (λ v p → let q , r = fst (meet-exact _ _ v) p in into _ _ v (snd (fst (meet-exact _ _ v) q)) r) (apart-empty xs t s b c z)

      ----------------------------------------------------------------
      -- 6. The verdict

      private
        G  = all-groups t
        P  = read N t (pairs-in G)
        R  = read N t (triples-in G)
        ms = names (everyone n)

        -- If no four are named and nothing is lacking, each four are covered.
        reads-cover : uncovered-in N t G ≡ [] → missing R ≡ [] → Covered
        reads-cover f r i j k m p = pairs-first (apart t j i) (apart t k i) (apart t m i) (apart t k j) (apart t m j) (apart t m k) refl refl refl refl refl refl
          where
          Goal = (asked (triple k j i) ≡ 0) ⊎ ((asked (triple m j i) ≡ 0) ⊎ ((asked (triple m k i) ≡ 0) ⊎ (asked (triple m k j) ≡ 0)))

          shorter : (is js : List (Var n)) → ((ks : List (Var n)) → Picked is ks → Picked js ks) → (ks : List (Var n)) → Picked (i ∷ is) ks → Picked (i ∷ js) ks
          shorter is js h ks = still-first is js ks h

          without-j : (ks : List (Var n)) → Picked (j ∷ k ∷ m ∷ []) ks → Picked (k ∷ m ∷ []) ks
          without-j = later (k ∷ m ∷ [])
          without-k : (ks : List (Var n)) → Picked (j ∷ k ∷ m ∷ []) ks → Picked (j ∷ m ∷ []) ks
          without-k ks = still-first (k ∷ m ∷ []) (m ∷ []) ks (later (m ∷ []))
          without-m : (ks : List (Var n)) → Picked (j ∷ k ∷ m ∷ []) ks → Picked (j ∷ k ∷ []) ks
          without-m ks = still-first (k ∷ m ∷ []) (k ∷ []) ks λ ls → still-first (m ∷ []) [] ls (λ _ _ → tt)

          four-near : (apart t j i ≡ false) × ((apart t k i ≡ false) × (apart t m i ≡ false)) → (apart t k j ≡ false) × (apart t m j ≡ false) → apart t m k ≡ false → Goal
          four-near (ji , ki , mi) (kj , mj) mk = by (some-in N t (triple k j i)) (some-in N t (triple m j i)) (some-in N t (triple m k i)) (some-in N t (triple m k j)) refl refl refl refl
            where
            answered : (q : Question n) → q ∈ triples-in G → unasked N t q ≡ false
            answered = none-asked (triples-in G) r
            none : {f : Four n} → f ∈ [] → ⊥
            none ()
            by : (a b c e : Bool) → some-in N t (triple k j i) ≡ a → some-in N t (triple m j i) ≡ b → some-in N t (triple m k i) ≡ c → some-in N t (triple m k j) ≡ e → Goal
            by false _     _     _     a _ _ _ = inl (nothing-shared (triple k j i) (answered (triple k j i) (triple-read t i j k ms (ji , ki) kj (shorter _ _ without-m ms p))) a)
            by true  false _     _     _ b _ _ = inr (inl (nothing-shared (triple m j i) (answered (triple m j i) (triple-read t i j m ms (ji , mi) mj (shorter _ _ without-k ms p))) b))
            by true  true  false _     _ _ c _ = inr (inr (inl (nothing-shared (triple m k i) (answered (triple m k i) (triple-read t i k m ms (ki , mi) mk (shorter _ _ without-j ms p))) c)))
            by true  true  true  false _ _ _ e = inr (inr (inr (nothing-shared (triple m k j) (answered (triple m k j) (triple-read t j k m ms (kj , mj) mk (later (j ∷ k ∷ m ∷ []) ms p))) e)))
            by true  true  true  true  a b c e = ⊥-elim (none {four m k j i} (subst (four m k j i ∈_) f (named-if t N i j k m ms (ji , ki , mi) (kj , mj) mk (a , b , c , e) p)))

          pairs-first : (ji ki mi kj mj mk : Bool) → apart t j i ≡ ji → apart t k i ≡ ki → apart t m i ≡ mi → apart t k j ≡ kj → apart t m j ≡ mj → apart t m k ≡ mk → Goal
          pairs-first true  _     _     _     _     _     z _ _ _ _ _ = inl (pair-enough k j i (inr (inr z)))
          pairs-first false true  _     _     _     _     _ z _ _ _ _ = inl (pair-enough k j i (inr (inl z)))
          pairs-first false false true  _     _     _     _ _ z _ _ _ = inr (inl (pair-enough m j i (inr (inl z))))
          pairs-first false false false true  _     _     _ _ _ z _ _ = inl (pair-enough k j i (inl z))
          pairs-first false false false false true  _     _ _ _ _ z _ = inr (inl (pair-enough m j i (inl z)))
          pairs-first false false false false false true  _ _ _ _ _ z = inr (inr (inl (pair-enough m k i (inl z))))
          pairs-first false false false false false false a b c d e f = four-near (a , b , c) (d , e) f

        decided-is : (w : Nat) (fs : List (Four n)) (p r : Reading n) (u : Nat) → decided w fs p r ≡ number-is u →
                     (fs ≡ []) × ((missing p ≡ []) × ((missing r ≡ []) × ((w + amount r) - amount p ≡ u)))
        decided-is w []       (reading p [])      (reading r [])      u e = refl , refl , refl , cong (λ { (number-is v) → v ; _ → u }) e
        decided-is w []       (reading p [])      (reading r (_ ∷ _)) u ()
        decided-is w []       (reading p (_ ∷ _)) _                   u ()
        decided-is w (_ ∷ _)  _                   _                   u ()

        singles-are : (ys : Family X m) → all-singles (each number ys) ≡ singles ys
        singles-are {zero}  _        = refl
        singles-are {suc m} (ys , y) = cong (_+ number y) (singles-are ys)

      -- A number says that each four are covered.
      number-covers : (u : Nat) → verdict N t ≡ number-is u → Covered
      number-covers u e = let f , _ , r , _ = decided-is (all-singles N) (uncovered-in N t G) P R u e in reads-cover f r

      module _ (us : List A) (U : Listing d (Some xs) us) where

        verdict-right : (u : Nat) → verdict N t ≡ number-is u → size us ≡ u
        verdict-right u e = by (decided-is (all-singles N) (uncovered-in N t G) P R u e)
          where
          by : _ → size us ≡ u
          by (_ , p , r , o) = trans (sym (taken-back (size us) (amount P) (all-singles N + amount R)
            (trans (cong (size us +_) (trans (read-right xs t s (pairs-in G) p) (pairs-total xs t s)))
              (trans (thin-exact xs us U (covered-thin (number-covers u e))) (sym (both (singles-are xs) (trans (read-right xs t s (triples-in G) r) (triples-total xs t s)))))))) o

        -- Limits that were safe are still safe.
        closed-inside : (k : Limits) → Inside k (size us) → Inside (closed-by (verdict N t) k) (size us)
        closed-inside k h = by (verdict N t) refl
          where
          by : (v : Verdict n) → verdict N t ≡ v → Inside (closed-by v k) (size us)
          by (number-is u)   e = subst (λ w → Inside (from-to w w) (size us)) (verdict-right u e) (≤-refl (size us) , ≤-refl (size us))
          by (uncovered _ _) _ = h
          by (lacking _ _)   _ = h

      ----------------------------------------------------------------
      -- 7. When there is no number

      private
        its-first : (fs : List (Four n)) (P R : Reading n) (f : Four n) (gs : List (Four n)) → decided (all-singles N) fs P R ≡ uncovered f gs → f ∈ fs
        its-first (g ∷ _) _                   _                   f gs e = inl (cong (λ { (uncovered h _) → h ; _ → g }) e)
        its-first []      (reading _ (_ ∷ _)) _                   f gs ()
        its-first []      (reading _ [])      (reading _ (_ ∷ _)) f gs ()
        its-first []      (reading _ [])      (reading _ [])      f gs ()

      -- Each three of the four that are named really share something.
      Open : Four n → Set
      Open (four m k j i) = Picked (i ∷ j ∷ k ∷ m ∷ []) ms ×
        ((asked (triple k j i) ≡ 0 → ⊥) × ((asked (triple m j i) ≡ 0 → ⊥) × ((asked (triple m k i) ≡ 0 → ⊥) × (asked (triple m k j) ≡ 0 → ⊥))))

      private
        any-open : (f : Four n) → f ∈ uncovered-in N t G → Open f
        any-open f p = by f (only-if t N ms f p)
          where
          by : (f : Four n) → Named t N ms f → Open f
          by (four m k j i) (q , a , b , c , e) = q , really (triple k j i) a , really (triple m j i) b , really (triple m k i) c , really (triple m k j) e

      uncovered-right : (f : Four n) (fs : List (Four n)) → verdict N t ≡ uncovered f fs → Open f
      uncovered-right f fs e = any-open f (its-first (uncovered-in N t G) P R f fs e)

      open-not-covered : (f : Four n) → Open f → Covered → ⊥
      open-not-covered (four m k j i) (q , a , b , c , e) h = by (h i j k m q)
        where
        by : _ → ⊥
        by (inl z)             = a z
        by (inr (inl z))       = b z
        by (inr (inr (inl z))) = c z
        by (inr (inr (inr z))) = e z

      -- If each four are covered, the verdict is a number as soon as the questions have answers.
      enough : Covered → AllHave meet number xs N t (pairs-in G) → AllHave meet number xs N t (triples-in G) → Σ Nat λ u → verdict N t ≡ number-is u
      enough h p r = by (uncovered-in N t G) P R (λ f q → open-not-covered f (any-open f q) h) (all-read xs t _ p) (all-read xs t _ r)
        where
        by : (fs : List (Four n)) (P R : Reading n) → ((f : Four n) → f ∈ fs → ⊥) → missing P ≡ [] → missing R ≡ [] → Σ Nat λ u → decided (all-singles N) fs P R ≡ number-is u
        by []      (reading _ _) (reading _ _) _ refl refl = _ , refl
        by (f ∷ _) _             _             h _    _    = ⊥-elim (h f (inl refl))

    -- Four that are named by one sound ledger: no sound ledger gives a number.
    no-number-ever : (t : Ledger n) → Sound xs t → (f : Four n) (fs : List (Four n)) → verdict N t ≡ uncovered f fs → (t′ : Ledger n) → Sound xs t′ → (u : Nat) → verdict N t′ ≡ number-is u → ⊥
    no-number-ever t s f fs e t′ s′ u e′ = open-not-covered t s f (uncovered-right t s f fs e) (number-covers t′ s′ u e′)

------------------------------------------------------------------------
-- 8. CA27F's blocks, and CA32R's client after any parts

module _ {j n : Nat} (which : Choice n) (way : Way j) (as : Family (Block j) n) (tried : Hints n) (steps : List Step) (period : Maybe Nat)
         (parts : List Nat) (us : List (Val j)) (U : Lists (D.Some as) us) where
  private
    module V = Covering (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right
    module W = Decides (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right
    T = known-after which way as tried steps period parts
    S = W.sound-after as (zeros way as tried) (zeros-empty way as tried) which steps period parts

  union-is : (u : Nat) → verdict (each tuples as) T ≡ number-is u → size us ≡ u
  union-is = V.verdict-right as T S us U

  -- CA32R's own limits, and then the verdict
  union-closed : let k = closed-by (verdict (each tuples as) T) (after-parts which way tried steps period parts as) in (lowest k ≤ size us) × (size us ≤ highest k)
  union-closed = V.closed-inside as T S us U _ (union-around which way as tried steps period us U parts)
