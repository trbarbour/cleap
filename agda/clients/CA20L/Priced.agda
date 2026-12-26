{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20L, the complete results of one tree, once, with their prices. A price is the number
-- of open decisions on the way. The record keeps the answers in the order of the search and the
-- greatest price of ANY way: failed ways and stopped ones are in that number, since they decide
-- whether a caller is cut. A caller selects by the fuel that it has itself.
module CA20L.Priced where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime
open import CA13I.Keys using (keys ; Agree ; agree-left ; agree-right ; both-extended)
open import CA13I.Replay using (Trace ; trace ; traced ; tracedC ; noted ; each-of ; on-answers)
open import Agda.Builtin.Nat using (_-_ ; _<_)

private variable
  A B C X : Set

------------------------------------------------------------------------
-- The search with a place to work at each answer. The worker gets the fuel that is left, the
-- decisions of this walk, newest first, and the answer. With `one` it is the search itself.

Worker : Set → Set → Set
Worker A C = Nat → Decisions → A → Outcome C

one : C → Outcome C
one c = outcome (c ∷ []) exhausted

walk  : Worker A C → Nat → Decisions → Decisions → Tree A → Outcome C
walkC : Worker A C → Maybe Bool → Nat → Decisions → Decisions → ID → Tree A → Tree A → Outcome C
walk h n own δ (ret a)        = h n own a
walk h n own δ (choice i l r) = walkC h (decided i δ) n own δ i l r
walk h n own δ fail           = outcome [] exhausted
walkC h (just false) n       own δ i l r = walk h n own δ l
walkC h (just true)  n       own δ i l r = walk h n own δ r
walkC h nothing      zero    own δ i l r = outcome [] cut
walkC h nothing      (suc n) own δ i l r = join (walk h n ((i , false) ∷ own) ((i , false) ∷ δ) l) (walk h n ((i , true) ∷ own) ((i , true) ∷ δ) r)

joined : {o o′ p p′ : Outcome A} → o ≡ o′ → p ≡ p′ → join o p ≡ join o′ p′
joined refl refl = refl

values traces : Worker A _
values n own a = one a
traces n own a = one (trace a own n)

walk-search  : (n : Nat) (own δ : Decisions) (t : Tree A) → walk values n own δ t ≡ search n δ t
walk-searchC : (m : Maybe Bool) (n : Nat) (own δ : Decisions) (i : ID) (l r : Tree A) → walkC values m n own δ i l r ≡ searchC m n δ i l r
walk-search n own δ (ret a)        = refl
walk-search n own δ (choice i l r) = walk-searchC (decided i δ) n own δ i l r
walk-search n own δ fail           = refl
walk-searchC (just false) n       own δ i l r = walk-search n own δ l
walk-searchC (just true)  n       own δ i l r = walk-search n own δ r
walk-searchC nothing      zero    own δ i l r = refl
walk-searchC nothing      (suc n) own δ i l r = joined (walk-search n _ _ l) (walk-search n _ _ r)

private
  ++-assoc : (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
  ++-assoc []       ys zs = refl
  ++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

  ++-[] : (xs : List A) → xs ++ [] ≡ xs
  ++-[] []       = refl
  ++-[] (x ∷ xs) = cong (x ∷_) (++-[] xs)

  each-++ : (f : A → B) (xs ys : List A) → each-of f (xs ++ ys) ≡ each-of f xs ++ each-of f ys
  each-++ f []       ys = refl
  each-++ f (x ∷ xs) ys = cong (f x ∷_) (each-++ f xs ys)

  each-same : {f g : A → B} → ((x : A) → f x ≡ g x) → (xs : List A) → each-of f xs ≡ each-of g xs
  each-same e []       = refl
  each-same {f = f} {g} e (x ∷ xs) = two (e x) (each-same e xs)
    where
    two : {b c : _} {bs cs : List _} → b ≡ c → bs ≡ cs → b ∷ bs ≡ c ∷ cs
    two refl refl = refl

  each-twice : (f : B → C) (g : A → B) (xs : List A) → each-of f (each-of g xs) ≡ each-of (λ x → f (g x)) xs
  each-twice f g []       = refl
  each-twice f g (x ∷ xs) = cong (f (g x) ∷_) (each-twice f g xs)

  outcomes : {xs ys : List A} {p q : Status} → xs ≡ ys → p ≡ q → outcome xs p ≡ outcome ys q
  outcomes refl refl = refl

  after : Decisions → Trace A → Trace A
  after own (trace a Δ g) = trace a (Δ ++ own) g

  walk-after  : (n : Nat) (own δ : Decisions) (t : Tree A) → walk traces n own δ t ≡ on-answers (after own) (traced n δ t)
  walk-afterC : (m : Maybe Bool) (n : Nat) (own δ : Decisions) (i : ID) (l r : Tree A) → walkC traces m n own δ i l r ≡ on-answers (after own) (tracedC m n δ i l r)
  walk-after n own δ (ret a)        = refl
  walk-after n own δ (choice i l r) = walk-afterC (decided i δ) n own δ i l r
  walk-after n own δ fail           = refl
  walk-afterC (just false) n       own δ i l r = walk-after n own δ l
  walk-afterC (just true)  n       own δ i l r = walk-after n own δ r
  walk-afterC nothing      zero    own δ i l r = refl
  walk-afterC {A = A} nothing (suc n) own δ i l r = trans (joined (side false l) (side true r))
    (outcomes (sym (each-++ (after own) (each-of (noted i false) (answers (traced n ((i , false) ∷ δ) l))) (each-of (noted i true) (answers (traced n ((i , true) ∷ δ) r))))) refl)
    where
    side : (b : Bool) (t : Tree A) → walk traces n ((i , b) ∷ own) ((i , b) ∷ δ) t ≡ on-answers (after own) (on-answers (noted i b) (traced n ((i , b) ∷ δ) t))
    side b t = trans (walk-after n ((i , b) ∷ own) ((i , b) ∷ δ) t) (outcomes (trans
      (each-same (λ x → sym (cong (λ Δ → trace (Trace.value x) Δ (Trace.spare x)) (++-assoc (Trace.made x) ((i , b) ∷ []) own))) (answers (traced n ((i , b) ∷ δ) t)))
      (sym (each-twice (after own) (noted i b) (answers (traced n ((i , b) ∷ δ) t))))) refl)

  each-id : (xs : List (Trace A)) → each-of (after []) xs ≡ xs
  each-id []       = refl
  each-id (x ∷ xs) = two (cong (λ Δ → trace (Trace.value x) Δ (Trace.spare x)) (++-[] (Trace.made x))) (each-id xs)
    where
    two : {b c : _} {bs cs : List _} → b ≡ c → bs ≡ cs → b ∷ bs ≡ c ∷ cs
    two refl refl = refl

walk-traced : (n : Nat) (δ : Decisions) (t : Tree A) → walk traces n [] δ t ≡ traced n δ t
walk-traced n δ t = trans (walk-after n [] δ t) (outcomes (each-id (answers (traced n δ t))) refl)

------------------------------------------------------------------------
-- The record

record Priced (X : Set) : Set where
  constructor priced
  field
    rows     : List (Nat × X)
    greatest : Nat
open Priced public

larger : Nat → Nat → Nat
larger a b = by (a < b)
  where
  by : Bool → Nat
  by true  = b
  by false = a

beside : Priced X → Priced X → Priced X
beside (priced xs a) (priced ys b) = priced (xs ++ ys) (larger a b)

-- `n` is a limit for this walk, and `k` the price up to here. Where the limit is used up, the
-- ways through the next split cost at least one more.
gather  : (Decisions → B → X) → Nat → Nat → Decisions → Decisions → Tree B → Priced X
gatherC : (Decisions → B → X) → Maybe Bool → Nat → Nat → Decisions → Decisions → ID → Tree B → Tree B → Priced X
gather f n k own δ (ret b)        = priced ((k , f own b) ∷ []) k
gather f n k own δ (choice i l r) = gatherC f (decided i δ) n k own δ i l r
gather f n k own δ fail           = priced [] k
gatherC f (just false) n       k own δ i l r = gather f n k own δ l
gatherC f (just true)  n       k own δ i l r = gather f n k own δ r
gatherC f nothing      zero    k own δ i l r = priced [] (suc k)
gatherC f nothing      (suc n) k own δ i l r = beside (gather f n (suc k) ((i , false) ∷ own) ((i , false) ∷ δ) l) (gather f n (suc k) ((i , true) ∷ own) ((i , true) ∷ δ) r)

-- What a caller with fuel `m` gets. If the greatest price is within it, no row is compared.
all-rows some-rows : (Nat → X → C) → Nat → List (Nat × X) → List C
all-rows use m []             = []
all-rows use m ((p , x) ∷ xs) = use (m - p) x ∷ all-rows use m xs

keep-row : Bool → C → List C → List C
keep-row true  c cs = cs
keep-row false c cs = c ∷ cs

some-rows use m []             = []
some-rows use m ((p , x) ∷ xs) = keep-row (m < p) (use (m - p) x) (some-rows use m xs)

selectB : Bool → (Nat → X → C) → Nat → List (Nat × X) → Outcome C
selectB true  use m xs = outcome (some-rows use m xs) cut
selectB false use m xs = outcome (all-rows use m xs) exhausted

select : (Nat → X → C) → Nat → Priced X → Outcome C
select use m (priced xs g) = selectB (m < g) use m xs

------------------------------------------------------------------------
-- Numbers

private
  over : (k m : Nat) → ((k + m) < k) ≡ false
  over zero    m = refl
  over (suc k) m = over k m

  under : (k : Nat) → ((k + 0) < suc k) ≡ true
  under zero    = refl
  under (suc k) = under k

  left-after : (k m : Nat) → (k + m) - k ≡ m
  left-after zero    m = refl
  left-after (suc k) m = left-after k m

  +-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
  +-suc zero    b = refl
  +-suc (suc a) b = cong suc (+-suc a b)

  <-suc : (m k : Nat) → (m < k) ≡ true → (m < suc k) ≡ true
  <-suc zero    k       e = refl
  <-suc (suc m) zero    ()
  <-suc (suc m) (suc k) e = <-suc m k e

  <-then : (m a b : Nat) → (a < b) ≡ true → (m < a) ≡ true → (m < b) ≡ true
  <-then m       zero    b       e ()
  <-then m       (suc a) zero    () e′
  <-then zero    (suc a) (suc b) e e′ = refl
  <-then (suc m) (suc a) (suc b) e e′ = <-then m a b e e′

  not-less : (m a b : Nat) → (a < b) ≡ false → (m < b) ≡ true → (m < a) ≡ true
  not-less m       a       zero    e ()
  not-less m       zero    (suc b) () e′
  not-less zero    (suc a) (suc b) e e′ = refl
  not-less (suc m) (suc a) (suc b) e e′ = not-less m a b e e′

  either : Bool → Bool → Bool
  either true  _ = true
  either false b = b

  less-larger : (m a b : Nat) → (m < larger a b) ≡ either (m < a) (m < b)
  less-larger m a b with a < b in e
  ... | true  = first (m < a) refl
    where
    first : (c : Bool) → (m < a) ≡ c → (m < b) ≡ either c (m < b)
    first true  u = <-then m a b e u
    first false u = refl
  ... | false = second (m < a) (m < b) refl refl
    where
    second : (c d : Bool) → (m < a) ≡ c → (m < b) ≡ d → c ≡ either c d
    second true  d     u v = refl
    second false false u v = refl
    second false true  u v = trans (sym u) (not-less m a b e v)

------------------------------------------------------------------------
-- Selecting, with every row compared. It is the same, since no answer costs more than the
-- greatest price.

private
  at-most : Bool → Status
  at-most true  = cut
  at-most false = exhausted

  spec : (Nat → X → C) → Nat → Priced X → Outcome C
  spec use m (priced xs g) = outcome (some-rows use m xs) (at-most (m < g))

  kept-++ : (b : Bool) (c : C) (cs ds : List C) → keep-row b c (cs ++ ds) ≡ keep-row b c cs ++ ds
  kept-++ true  c cs ds = refl
  kept-++ false c cs ds = refl

  some-++ : (use : Nat → X → C) (m : Nat) (xs ys : List (Nat × X)) → some-rows use m (xs ++ ys) ≡ some-rows use m xs ++ some-rows use m ys
  some-++ use m []             ys = refl
  some-++ use m ((p , x) ∷ xs) ys = trans (cong (keep-row (m < p) (use (m - p) x)) (some-++ use m xs ys)) (kept-++ (m < p) _ (some-rows use m xs) _)

  all-++ : (use : Nat → X → C) (m : Nat) (xs ys : List (Nat × X)) → all-rows use m (xs ++ ys) ≡ all-rows use m xs ++ all-rows use m ys
  all-++ use m []             ys = refl
  all-++ use m ((p , x) ∷ xs) ys = cong (use (m - p) x ∷_) (all-++ use m xs ys)

  statuses : (c d : Bool) → at-most (either c d) ≡ both (at-most c) (at-most d)
  statuses true  d = refl
  statuses false d = refl

  spec-beside : (use : Nat → X → C) (m : Nat) (P Q : Priced X) → spec use m (beside P Q) ≡ join (spec use m P) (spec use m Q)
  spec-beside use m (priced xs a) (priced ys b) = outcomes (some-++ use m xs ys) (trans (cong at-most (less-larger m a b)) (statuses (m < a) (m < b)))

module _ {B X C : Set} (f : Decisions → B → X) (use : Nat → X → C) where

  private
    -- Below the price of the way so far there is nothing but a cut.
    too-low  : (m n k : Nat) (own δ : Decisions) (t : Tree B) → (m < k) ≡ true → spec use m (gather f n k own δ t) ≡ outcome [] cut
    too-lowC : (d : Maybe Bool) (m n k : Nat) (own δ : Decisions) (i : ID) (l r : Tree B) → (m < k) ≡ true → spec use m (gatherC f d n k own δ i l r) ≡ outcome [] cut
    too-low m n k own δ (ret b)        e = outcomes (cong (λ c → keep-row c (use (m - k) (f own b)) []) e) (cong at-most e)
    too-low m n k own δ (choice i l r) e = too-lowC (decided i δ) m n k own δ i l r e
    too-low m n k own δ fail           e = cong (λ c → outcome [] (at-most c)) e
    too-lowC (just false) m n       k own δ i l r e = too-low m n k own δ l e
    too-lowC (just true)  m n       k own δ i l r e = too-low m n k own δ r e
    too-lowC nothing      m zero    k own δ i l r e = cong (λ c → outcome [] (at-most c)) (<-suc m k e)
    too-lowC nothing      m (suc n) k own δ i l r e = trans (spec-beside use m L R)
      (joined (too-low m n (suc k) _ _ l (<-suc m k e)) (too-low m n (suc k) _ _ r (<-suc m k e)))
      where
      L = gather f n (suc k) ((i , false) ∷ own) ((i , false) ∷ δ) l
      R = gather f n (suc k) ((i , true) ∷ own) ((i , true) ∷ δ) r

    -- Within the greatest price every row fits.
    all-fit  : (m n k : Nat) (own δ : Decisions) (t : Tree B) → let P = gather f n k own δ t in (m < greatest P) ≡ false → some-rows use m (rows P) ≡ all-rows use m (rows P)
    all-fitC : (d : Maybe Bool) (m n k : Nat) (own δ : Decisions) (i : ID) (l r : Tree B) → let P = gatherC f d n k own δ i l r in (m < greatest P) ≡ false → some-rows use m (rows P) ≡ all-rows use m (rows P)
    all-fit m n k own δ (ret b)        e = cong (λ c → keep-row c (use (m - k) (f own b)) []) e
    all-fit m n k own δ (choice i l r) e = all-fitC (decided i δ) m n k own δ i l r e
    all-fit m n k own δ fail           e = refl
    all-fitC (just false) m n       k own δ i l r e = all-fit m n k own δ l e
    all-fitC (just true)  m n       k own δ i l r e = all-fit m n k own δ r e
    all-fitC nothing      m zero    k own δ i l r e = refl
    all-fitC nothing      m (suc n) k own δ i l r e =
      trans (some-++ use m (rows L) (rows R)) (trans (appended (all-fit m n (suc k) _ _ l (fst parts)) (all-fit m n (suc k) _ _ r (snd parts))) (sym (all-++ use m (rows L) (rows R))))
      where
      L = gather f n (suc k) ((i , false) ∷ own) ((i , false) ∷ δ) l
      R = gather f n (suc k) ((i , true) ∷ own) ((i , true) ∷ δ) r
      appended : {xs xs′ ys ys′ : List C} → xs ≡ xs′ → ys ≡ ys′ → xs ++ ys ≡ xs′ ++ ys′
      appended refl refl = refl
      split : (c d : Bool) → either c d ≡ false → (c ≡ false) × (d ≡ false)
      split true  d ()
      split false d e = refl , e
      parts = split _ _ (trans (sym (less-larger m (greatest L) (greatest R))) e)

  as-spec : (m n k : Nat) (own δ : Decisions) (t : Tree B) → select use m (gather f n k own δ t) ≡ spec use m (gather f n k own δ t)
  as-spec m n k own δ t = go (m < greatest P) refl
    where
    P = gather f n k own δ t
    go : (c : Bool) → (m < greatest P) ≡ c → selectB c use m (rows P) ≡ outcome (some-rows use m (rows P)) (at-most c)
    go true  e = refl
    go false e = cong (λ xs → outcome xs exhausted) (sym (all-fit m n k own δ t e))

  ----------------------------------------------------------------------
  -- One record serves every caller that has decided the tree's keys alike and has no more fuel
  -- than the record's limit. `base` are decisions that the caller's walk made before it came here.

  module _ (h : Worker B C) (base : Decisions) (fits : (m : Nat) (own : Decisions) (b : B) → h m (own ++ base) b ≡ one (use m (f own b))) where

    private
      served  : (t : Tree B) (m n k : Nat) (own δ ε : Decisions) → m ≤ n → Agree (keys t) δ ε
              → spec use (k + m) (gather f n k own δ t) ≡ walk h m (own ++ base) ε t
      servedC : (d : Maybe Bool) (m n k : Nat) (own δ ε : Decisions) (i : ID) (l r : Tree B) → m ≤ n → Agree (keys l ++ keys r) δ ε
              → spec use (k + m) (gatherC f d n k own δ i l r) ≡ walkC h d m (own ++ base) ε i l r
      served (ret b)        m n k own δ ε p a = trans (outcomes (trans (cong (λ c → keep-row c (use ((k + m) - k) (f own b)) []) (over k m)) (cong (λ g → use g (f own b) ∷ []) (left-after k m))) (cong at-most (over k m))) (sym (fits m own b))
      served (choice i l r) m n k own δ ε p (e , a) = trans (servedC (decided i δ) m n k own δ ε i l r p a) (cong (λ d → walkC h d m (own ++ base) ε i l r) e)
      served fail           m n k own δ ε p a = cong (λ c → outcome [] (at-most c)) (over k m)
      servedC (just false) m       n       k own δ ε i l r p a = served l m n k own δ ε p (agree-left (keys l) (keys r) a)
      servedC (just true)  m       n       k own δ ε i l r p a = served r m n k own δ ε p (agree-right (keys l) (keys r) a)
      servedC nothing      zero    zero    k own δ ε i l r p a = cong (λ c → outcome [] (at-most c)) (under k)
      servedC nothing      zero    (suc n) k own δ ε i l r p a = trans (spec-beside use (k + 0) (gather f n (suc k) _ _ l) (gather f n (suc k) _ _ r))
        (joined (too-low (k + 0) n (suc k) _ _ l (under k)) (too-low (k + 0) n (suc k) _ _ r (under k)))
      servedC nothing      (suc m) zero    k own δ ε i l r () a
      servedC nothing      (suc m) (suc n) k own δ ε i l r p a = trans (spec-beside use (k + suc m) (gather f n (suc k) _ _ l) (gather f n (suc k) _ _ r)) (joined
        (side l false (both-extended (keys l) i false (agree-left (keys l) (keys r) a)))
        (side r true (both-extended (keys r) i true (agree-right (keys l) (keys r) a))))
        where
        side : (t : Tree B) (b : Bool) → Agree (keys t) ((i , b) ∷ δ) ((i , b) ∷ ε)
             → spec use (k + suc m) (gather f n (suc k) ((i , b) ∷ own) ((i , b) ∷ δ) t) ≡ walk h m ((i , b) ∷ (own ++ base)) ((i , b) ∷ ε) t
        side t b a′ = trans (cong (λ j → spec use j (gather f n (suc k) ((i , b) ∷ own) ((i , b) ∷ δ) t)) (+-suc k m)) (served t m n (suc k) ((i , b) ∷ own) ((i , b) ∷ δ) ((i , b) ∷ ε) p a′)

    select-right : (t : Tree B) (m n : Nat) (δ ε : Decisions) → m ≤ n → Agree (keys t) δ ε → select use m (gather f n 0 [] δ t) ≡ walk h m base ε t
    select-right t m n δ ε p a = trans (as-spec m n 0 [] δ t) (served t m n 0 [] δ ε p a)

-- The plain case: a caller's search of the tree, from a record made for another caller
select-search : (t : Tree B) (m n : Nat) (δ ε : Decisions) → m ≤ n → Agree (keys t) δ ε → select (λ _ b → b) m (gather (λ _ b → b) n 0 [] δ t) ≡ search m ε t
select-search t m n δ ε p a = trans (select-right (λ _ b → b) (λ _ b → b) values [] (λ _ _ _ → refl) t m n δ ε p a) (walk-search m [] ε t)
