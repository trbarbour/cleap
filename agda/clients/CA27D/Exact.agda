{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27D, the theorems, for all keys, decisions and guards. After any number of positions the
-- index says of every key which bit was decided for it, or else where it came first. The
-- conditions hold of the same rows as CA19B's, and the solver gives the same rows in the same order.
module CA27D.Exact where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime using (ID ; Decisions ; decided ; sameID ; mapMaybe)
open import CA10D.Agreement using (newest ; decided-newest)
open import CA11C.Agreement using (at-put)
open import CA11C.Compressed using (at ; put)
open import CA14C.Program
open import CA15A.Solve using (in-order)
open import CA18D.Order using (select-cong)
open import CA18D.Word using (preset ; presets ; same ; alias ; aliases ; consistent ; sameID-self ; sameID-sound)
open import CA19B.Told using (told ; told-right ; satisfies-++ ; solved)
open import CA27D.Index

private
  two : {A B C : Set} (f : A → B → C) {a a′ : A} {b b′ : B} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
  two f refl refl = refl

------------------------------------------------------------------------
-- 1. What the index says after `k` positions

-- The first of the first `k` positions that has the key `i`
first-in  : Nat → (n : Nat) → ID → Keys n → Maybe (Var n)
first-inC : {n : Nat} → Bool → Maybe (Var n) → Maybe (Var (suc n))
first-in zero    n       i _        = nothing
first-in (suc k) zero    i _        = nothing
first-in (suc k) (suc n) i (j , js) = first-inC (sameID i j) (first-in k n i js)
first-inC true  r = just (inl tt)
first-inC false r = mapMaybe inr r

or-else : {A : Set} → Maybe A → Maybe A → Maybe A
or-else (just a) r = just a
or-else nothing  r = r

private
  mapMaybe-∘ : {A B C : Set} (g : B → C) (f : A → B) (r : Maybe A) → mapMaybe g (mapMaybe f r) ≡ mapMaybe (λ a → g (f a)) r
  mapMaybe-∘ g f nothing  = refl
  mapMaybe-∘ g f (just _) = refl

  mapMaybe-newest : {A B : Set} (f : A → B) (s : Bool) (a : A) (r : Maybe A) → mapMaybe f (newest s a r) ≡ newest s (f a) (mapMaybe f r)
  mapMaybe-newest f true  a r = refl
  mapMaybe-newest f false a r = refl

  -- Keys that the test calls equal have the same entry.
  same-entry : {m : Nat} (T : Index m) (i j : ID) → sameID i j ≡ true → at T i ≡ at T j
  same-entry T i j e = cong (at T) (sameID-sound i j e)

  learnt : {m : Nat} (T : Index m) (i j : ID) (x : Var m) (rest : Maybe (Var m))
         → or-else (at (learn (at T j) j x T) i) (mapMaybe var rest) ≡ or-else (at T i) (mapMaybe var (newest (sameID i j) x rest))
  learnt T i j x rest = go (at T j) (sameID i j) refl refl
    where
    go : (r : Maybe (Term _)) (s : Bool) → at T j ≡ r → sameID i j ≡ s
       → or-else (at (learn r j x T) i) (mapMaybe var rest) ≡ or-else (at T i) (mapMaybe var (newest s x rest))
    go (just t) true  e h rewrite trans (same-entry T i j h) e = refl
    go (just t) false e h = refl
    go nothing  true  e h rewrite at-put j (var x) T i | h | trans (same-entry T i j h) e = refl
    go nothing  false e h rewrite at-put j (var x) T i | h = refl

after-right : {m : Nat} (k n : Nat) (to : Var n → Var m) (T : Index m) (ks : Keys n) (i : ID)
            → at (after k n to T ks) i ≡ or-else (at T i) (mapMaybe (λ x → var (to x)) (first-in k n i ks))
after-right zero    n       to T _        i = none (at T i)
  where
  none : {A : Set} (r : Maybe A) → r ≡ or-else r nothing
  none (just _) = refl
  none nothing  = refl
after-right (suc k) zero    to T _        i = none (at T i)
  where
  none : {A : Set} (r : Maybe A) → r ≡ or-else r nothing
  none (just _) = refl
  none nothing  = refl
after-right (suc k) (suc n) to T (j , js) i = trans (after-right k n (λ x → to (inr x)) (learn (at T j) j (to (inl tt)) T) js i)
  (trans (cong (or-else (at (learn (at T j) j (to (inl tt)) T) i)) (sym (mapMaybe-∘ var (λ x → to (inr x)) later)))
  (trans (learnt T i j (to (inl tt)) (mapMaybe (λ x → to (inr x)) later)) (cong (or-else (at T i)) (moved (sameID i j) later))))
  where
  later = first-in k n i js
  moved : (s : Bool) (r : Maybe (Var n)) → mapMaybe var (newest s (to (inl tt)) (mapMaybe (λ x → to (inr x)) r)) ≡ mapMaybe (λ x → var (to x)) (first-inC s r)
  moved true  r        = refl
  moved false nothing  = refl
  moved false (just _) = refl

decisions-right : {m : Nat} (δ : Decisions) (i : ID) → at (decisions {m} δ) i ≡ mapMaybe bit (decided i δ)
decisions-right []            i = refl
decisions-right ((j , b) ∷ δ) i = trans (at-put j (bit b) (decisions δ) i) (trans (cong (newest (sameID i j) (bit b)) (decisions-right δ i))
  (trans (sym (mapMaybe-newest bit (sameID i j) b (decided i δ))) (cong (mapMaybe bit) (sym (decided-newest j b δ i)))))

-- THE INVARIANT, at every prefix: the decided bit, or else the first position so far
every-prefix : (k n : Nat) (δ : Decisions) (ks : Keys n) (i : ID) → at (prefix k n δ ks) i ≡ or-else (mapMaybe bit (decided i δ)) (mapMaybe var (first-in k n i ks))
every-prefix k n δ ks i = trans (after-right k n (λ x → x) (decisions δ) ks i) (cong (λ r → or-else r (mapMaybe var (first-in k n i ks))) (decisions-right δ i))

-- The one pass ends with the index of all positions.
pass-after : {m : Nat} (n : Nat) (to : Var n → Var m) (T : Index m) (ks : Keys n) → snd (pass n to T ks) ≡ after n n to T ks
pass-after zero    to T _        = refl
pass-after (suc n) to T (i , is) = pass-after n (λ x → to (inr x)) (learn (at T i) i (to (inl tt)) T) is

index-right : (n : Nat) (δ : Decisions) (ks : Keys n) (i : ID) → at (index n δ ks) i ≡ or-else (mapMaybe bit (decided i δ)) (mapMaybe var (first-in n n i ks))
index-right n δ ks i = trans (cong (λ T → at T i) (pass-after n (λ x → x) (decisions δ) ks)) (every-prefix n n δ ks i)

-- The two questions
preset-right : (n : Nat) (δ : Decisions) (ks : Keys n) (i : ID) → preset-of (at (index n δ ks) i) ≡ decided i δ
preset-right n δ ks i = trans (cong preset-of (index-right n δ ks i)) (go (decided i δ) (first-in n n i ks))
  where
  go : (d : Maybe Bool) (r : Maybe (Var n)) → preset-of (or-else (mapMaybe bit d) (mapMaybe var r)) ≡ d
  go (just _) r        = refl
  go nothing  nothing  = refl
  go nothing  (just _) = refl

first-right : (n : Nat) (δ : Decisions) (ks : Keys n) (i : ID) → decided i δ ≡ nothing → first-of (at (index n δ ks) i) ≡ first-in n n i ks
first-right n δ ks i e = trans (cong first-of (index-right n δ ks i)) (trans (cong (λ d → first-of (or-else (mapMaybe bit d) (mapMaybe var (first-in n n i ks)))) e) (go (first-in n n i ks)))
  where
  go : (r : Maybe (Var n)) → first-of (mapMaybe var r) ≡ r
  go nothing  = refl
  go (just _) = refl

-- What `first-in` means: the position has the key, and none before it does. `nothing` is said
-- only if no position has it.
key-at : (n : Nat) → Keys n → Var n → ID
key-at (suc n) (i , is) (inl _) = i
key-at (suc n) (i , is) (inr x) = key-at n is x

Before : (n : Nat) → Var n → Var n → Set
Before (suc n) (inl _) (inl _) = ⊥
Before (suc n) (inl _) (inr _) = ⊤
Before (suc n) (inr _) (inl _) = ⊥
Before (suc n) (inr x) (inr y) = Before n x y

First : (n : Nat) → ID → Keys n → Maybe (Var n) → Set
First n i ks (just x) = (key-at n ks x ≡ i) × ((y : Var n) → Before n y x → sameID i (key-at n ks y) ≡ false)
First n i ks nothing  = (y : Var n) → sameID i (key-at n ks y) ≡ false

first-is : (n : Nat) (i : ID) (ks : Keys n) → First n i ks (first-in n n i ks)
first-is zero    i _        = λ ()
first-is (suc n) i (j , js) = go (sameID i j) (first-in n n i js) refl (first-is n i js)
  where
  go : (s : Bool) (r : Maybe (Var n)) → sameID i j ≡ s → First n i js r → First (suc n) i (j , js) (first-inC s r)
  go true  r        e f       = sym (sameID-sound i j e) , λ { (inl _) () ; (inr _) () }
  go false nothing  e f       = λ { (inl _) → e ; (inr y) → f y }
  go false (just x) e (k , f) = k , λ { (inl _) _ → e ; (inr y) p → f y p }

------------------------------------------------------------------------
-- 2. The conditions hold of a row exactly if it is consistent

private
  -- CA18D's test of the presets, by any function that says what is known of a key
  by : (n : Nat) → (ID → Maybe Bool) → Keys n → Bits n → Bool
  by zero    s _        _       = true
  by (suc n) s (i , is) (b , ρ) = preset (s i) b && by n s is ρ

  by-decided : (n : Nat) (s : ID → Maybe Bool) (δ : Decisions) → ((i : ID) → s i ≡ decided i δ) → (ks : Keys n) (ρ : Bits n) → by n s ks ρ ≡ presets n δ ks ρ
  by-decided zero    s δ e _        _       = refl
  by-decided (suc n) s δ e (i , is) (b , ρ) = two _&&_ (cong (λ m → preset m b) (e i)) (by-decided n s δ e is ρ)

  crossed : (a b c d : Bool) → ((a && b) && (c && d)) ≡ ((a && c) && (b && d))
  crossed false b     c     d = refl
  crossed true  false false d = refl
  crossed true  false true  d = refl
  crossed true  true  c     d = refl

  -- If `t` knows as much as `s` and also the bit `b` of the key `i`, then the presets of `t` are
  -- those of `s` and the equalities with a position of that key.
  gained : (n : Nat) (s t : ID → Maybe Bool) (i : ID) (b : Bool) → ((j : ID) (c : Bool) → preset (t j) c ≡ (preset (s j) c && same (sameID j i) b c))
         → (ks : Keys n) (ρ : Bits n) → by n t ks ρ ≡ (by n s ks ρ && alias n i b ks ρ)
  gained zero    s t i b e _        _       = refl
  gained (suc n) s t i b e (j , js) (c , ρ) = trans (two _&&_ (e j c) (gained n s t i b e js ρ)) (crossed (preset (s j) c) _ _ _)

  &&-true : (a : Bool) → (a && true) ≡ a
  &&-true true  = refl
  &&-true false = refl

  itself : (b c : Bool) → same-bit b c ≡ (same-bit b c && same-bit b c)
  itself true  true  = refl
  itself true  false = refl
  itself false true  = refl
  itself false false = refl

  equal-bits : (b c : Bool) → same-bit b c ≡ true → b ≡ c
  equal-bits true  true  _ = refl
  equal-bits false false _ = refl

  -- Moving one test: `a` and the rest, where `u` is the presets, `v` the equalities of the first position and `w` the others
  regroup : (a u v w : Bool) → (a && ((u && v) && w)) ≡ ((a && u) && (v && w))
  regroup false u     v w = refl
  regroup true  false v w = refl
  regroup true  true  v w = refl

  -- What the index knows of a key, if the row is `ω`
  view : {m : Nat} → Bits m → Index m → ID → Maybe Bool
  view {m} ω T i = mapMaybe (value m ω) (at T i)

pass-right : {m : Nat} (n : Nat) (to : Var n → Var m) (T : Index m) (ks : Keys n) (ω : Bits m) (ρ : Bits n) → ((x : Var n) → look m ω (to x) ≡ look n ρ x)
           → satisfies m (fst (pass n to T ks)) ω ≡ (by n (view ω T) ks ρ && aliases n ks ρ)
pass-right zero        to T _        ω _       e = refl
pass-right {m} (suc n) to T (i , is) ω (b , ρ) e = go (at T i) refl
  where
  rest : (T : Index m) → satisfies m (fst (pass n (λ x → to (inr x)) T is)) ω ≡ (by n (view ω T) is ρ && aliases n is ρ)
  rest T = pass-right n (λ x → to (inr x)) T is ω ρ (λ x → e (inr x))
  U = by n (view ω T) is ρ
  V = alias n i b is ρ
  W = aliases n is ρ
  go : (r : Maybe (Term m)) → at T i ≡ r
     → satisfies m (fst (passC r n to T i is)) ω ≡ ((preset (mapMaybe (value m ω) r) b && U) && (V && W))
  go (just t) p = trans (two (λ c z → same-bit (value m ω t) c && z) (e (inl tt)) (rest T)) (by-bit (same-bit (value m ω t) b) refl)
    where
    by-bit : (q : Bool) → same-bit (value m ω t) b ≡ q → (q && (U && W)) ≡ ((q && U) && (V && W))
    by-bit false _ = refl
    by-bit true  q = trans (cong (_&& W) (gained n (view ω T) (view ω T) i b known is ρ)) (regroup true U V W)
      where
      known : (j : ID) (c : Bool) → preset (view ω T j) c ≡ (preset (view ω T j) c && same (sameID j i) b c)
      known j c = at-key (sameID j i) refl
        where
        at-key : (s : Bool) → sameID j i ≡ s → preset (view ω T j) c ≡ (preset (view ω T j) c && same s b c)
        at-key false h = sym (&&-true _)
        at-key true  h rewrite trans (same-entry T j i h) p | equal-bits (value m ω t) b q = itself b c
  go nothing  p = trans (rest (put i (var (to (inl tt))) T)) (trans (cong (_&& W) (gained n (view ω T) (view ω (put i (var (to (inl tt))) T)) i b known is ρ)) (regroup true U V W))
    where
    known : (j : ID) (c : Bool) → preset (view ω (put i (var (to (inl tt))) T) j) c ≡ (preset (view ω T j) c && same (sameID j i) b c)
    known j c rewrite at-put i (var (to (inl tt))) T j = at-key (sameID j i) refl
      where
      at-key : (s : Bool) → sameID j i ≡ s → preset (mapMaybe (value m ω) (newest s (var (to (inl tt))) (at T j))) c ≡ (preset (view ω T j) c && same s b c)
      at-key false h = sym (&&-true _)
      at-key true  h rewrite trans (same-entry T j i h) p | e (inl tt) = refl

indexed-right : (n : Nat) (δ : Decisions) (ks : Keys n) (ρ : Bits n) → satisfies n (indexed n δ ks) ρ ≡ consistent n δ ks ρ
indexed-right n δ ks ρ = trans (pass-right n (λ x → x) (decisions δ) ks ρ ρ (λ _ → refl))
  (cong (_&& aliases n ks ρ) (by-decided n (view ρ (decisions δ)) δ knows ks ρ))
  where
  back : (d : Maybe Bool) → mapMaybe (value n ρ) (mapMaybe bit d) ≡ d
  back nothing  = refl
  back (just _) = refl
  knows : (i : ID) → view ρ (decisions δ) i ≡ decided i δ
  knows i = trans (cong (mapMaybe (value n ρ)) (decisions-right δ i)) (back (decided i δ))

-- ACCEPTANCE: the same rows as by CA19B's conditions, also if keys are repeated or were decided
same-models : (n : Nat) (δ : Decisions) (ks : Keys n) (ρ : Bits n) → satisfies n (indexed n δ ks) ρ ≡ satisfies n (told n δ ks) ρ
same-models n δ ks ρ = trans (indexed-right n δ ks ρ) (sym (told-right n δ ks ρ))

-- The solver's list, with its order
same-rows : (n : Nat) (δ : Decisions) (ks : Keys n) (gs : Guards n) → solved-by-index n δ ks gs ≡ solved n δ ks gs
same-rows n δ ks gs = trans (in-order n (indexed n δ ks ++ gs)) (trans (select-cong tests (rows n)) (sym (in-order n (told n δ ks ++ gs))))
  where
  tests : (ρ : Bits n) → satisfies n (indexed n δ ks ++ gs) ρ ≡ satisfies n (told n δ ks ++ gs) ρ
  tests ρ = trans (satisfies-++ n (indexed n δ ks) gs ρ) (trans (cong (_&& satisfies n gs ρ) (same-models n δ ks ρ)) (sym (satisfies-++ n (told n δ ks) gs ρ)))
