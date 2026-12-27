{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29C, the bits of names that the two ways look at. A step compares one bit of two words or
-- finds that one of them ends, as in CA27D. The list's account passes the newer names until it finds
-- the key. The index's account has all its parts: the decisions are written first, each position
-- asks, and a new key is written, with the shared bits copied. These count the definitions. A lazy
-- program may do less.
module CA29C.Cost where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (ID ; Decisions ; sameID ; _≤_ ; ≤-refl ; ≤-suc)
open import CA10C.Polynomials using (+-zero ; +-suc ; +-swap ; *-suc ; +-comm ; +-assoc ; *-distribˡ ; *-distribʳ ; *-assoc ; *-comm)
open import CA10E.Budgets using (≤-trans)
open import CA10D.Agreement using (newest)
open import CA11C.Agreement using (at-put)
open import CA11C.Compressed using (leaf ; at ; put ; Meet ; same ; beyond ; inside ; apart ; meet)
open import CA11C.Size using (+-mono ; ≤-by) renaming (length to long)
open import CA14C.Program using (Keys ; Var ; Term ; var ; bit)
open import CA14C.Project using (size)
open import CA18D.Word using (length ; need ; open-keys ; open-keysC ; shut)
open import CA19A.Compile using (number ; pick)
open import CA19B.Told using (told)
open import CA27D.Cost
open import CA27D.Index using (Index ; decisions ; learn)
open import CA29C.Told
open import Link.States using (sameID-refl)
open import Agda.Builtin.Nat using (_*_)

private variable
  n : Nat

------------------------------------------------------------------------
-- 1. The list: a question passes the names in front of its key.

asked    : ID → Entries n → Nat
asked-on : Bool → ID → Entries n → Nat
asked i []             = 0
asked i ((j , _) ∷ es) = meets i j + asked-on (sameID i j) i es
asked-on true  i es = 0
asked-on false i es = asked i es

comparing : (n m : Nat) → (Var m → Var n) → Entries n → Keys m → Nat
comparing n zero    to es _        = 0
comparing n (suc m) to es (i , is) = asked i es + comparing n m (λ x → to (inr x)) (grown (means es i) i (to (inl tt)) es) is

listing : (n : Nat) → Decisions → Keys n → Nat
listing n δ ks = comparing n n (λ x → x) (begun δ) ks

------------------------------------------------------------------------
-- 2. The index: the decisions, the questions and the writes

module _ {m : Nat} where

  opening : Decisions → Nat
  opening []            = 0
  opening ((i , _) ∷ δ) = written (decisions {m} δ) i + opening δ

indexing : (n : Nat) → Decisions → Keys n → Nat
indexing n δ ks = opening {n} δ + (asking n δ ks + writing n δ ks)

twice-long : ID → Nat
twice-long i = suc (long i) + long i

opening-≤ : {m : Nat} (δ : Decisions) → opening {m} δ ≤ total twice-long (names δ)
opening-≤ []            = tt
opening-≤ {m} ((i , _) ∷ δ) = +-mono (written (decisions {m} δ) i) (twice-long i) (opening {m} δ) (total twice-long (names δ)) (written-≤ (decisions {m} δ) i) (opening-≤ {m} δ)

-- THE INDEX'S BITS ARE LINEAR IN THE NAMES' LENGTHS: twice those of the decisions and of the new
-- keys, and once those of the positions.
index-bits : (n : Nat) → Decisions → Keys n → Nat
index-bits n δ ks = total twice-long (names δ) + (total (λ i → suc (long i)) (each-key n ks) + total twice-long (open-keys n (shut δ) ks))

indexing-≤ : (n : Nat) (δ : Decisions) (ks : Keys n) → indexing n δ ks ≤ index-bits n δ ks
indexing-≤ n δ ks = +-mono (opening {n} δ) _ (asking n δ ks + writing n δ ks) _ (opening-≤ {n} δ) (+-mono (asking n δ ks) _ (writing n δ ks) _ (asking-≤ n δ ks) (writing-≤ n δ ks))

------------------------------------------------------------------------
-- 3. The list's bits, from above

meets-≤ : (i j : ID) → meets i j ≤ suc (long i)
meets-≤ []          j           = tt
meets-≤ (false ∷ i) []          = tt
meets-≤ (true ∷ i)  []          = tt
meets-≤ (false ∷ i) (false ∷ j) = meets-≤ i j
meets-≤ (true ∷ i)  (true ∷ j)  = meets-≤ i j
meets-≤ (false ∷ i) (true ∷ j)  = tt
meets-≤ (true ∷ i)  (false ∷ j) = tt

private
  add-left : (k a b : Nat) → a ≤ b → a ≤ k + b
  add-left zero    a b p = p
  add-left (suc k) a b p = ≤-suc a (k + b) (add-left k a b p)

  times-mono : (a b c d : Nat) → a ≤ b → c ≤ d → a * c ≤ b * d
  times-mono zero    b       c d p q = tt
  times-mono (suc a) (suc b) c d p q = +-mono c d (a * c) (b * d) q (times-mono a b c d p q)

  begun-long : {m : Nat} (δ : Decisions) → length (begun {m} δ) ≡ length δ
  begun-long []      = refl
  begun-long (_ ∷ δ) = cong suc (begun-long δ)

asked-≤ : (i : ID) (es : Entries n) → asked i es ≤ length es * suc (long i)
asked-≤ i []             = tt
asked-≤ i ((j , _) ∷ es) = +-mono (meets i j) (suc (long i)) (asked-on (sameID i j) i es) (length es * suc (long i)) (meets-≤ i j) (by (sameID i j))
  where
  by : (b : Bool) → asked-on b i es ≤ length es * suc (long i)
  by true  = tt
  by false = asked-≤ i es

-- With n positions and p decisions, each position passes at most n + p names.
listing-≤ : (L n : Nat) (δ : Decisions) (ks : Keys n) → Within L (each-key n ks) → listing n δ ks ≤ n * ((length δ + n) * suc L)
listing-≤ L n δ ks w = subst (λ k → listing n δ ks ≤ n * ((k + n) * suc L)) (begun-long δ) (go n (λ x → x) (begun δ) ks (length (begun {n} δ) + n) (≤-refl (length (begun {n} δ) + n)) w)
  where
  go : {n : Nat} (m : Nat) (to : Var m → Var n) (es : Entries n) (ks : Keys m) (k : Nat) → length es + m ≤ k → Within L (each-key m ks) → comparing n m to es ks ≤ m * (k * suc L)
  go zero    to es _        k h _       = tt
  go {n} (suc m) to es (i , is) k h (p , w) = +-mono (asked i es) (k * suc L) _ (m * (k * suc L))
    (≤-trans (asked i es) (length es * suc (long i)) (k * suc L) (asked-≤ i es) (times-mono (length es) k (suc (long i)) (suc L) (≤-trans (length es) (length es + suc m) k (first (length es) (suc m)) h) p))
    (go m _ (grown (means es i) i (to (inl tt)) es) is k (longer (means es i)) w)
    where
    first : (a b : Nat) → a ≤ a + b
    first zero    b = tt
    first (suc a) b = first a b
    less : length es + m ≤ k
    less = ≤-trans (length es + m) (length es + suc m) k (subst (length es + m ≤_) (sym (+-suc (length es) m)) (≤-suc (length es + m) (length es + m) (≤-refl (length es + m)))) h
    more : suc (length es) + m ≤ k
    more = subst (_≤ k) (+-suc (length es) m) h
    longer : (r : Maybe (Term n)) → length (grown r i (to (inl tt)) es) + m ≤ k
    longer nothing        = more
    longer (just (bit _)) = more
    longer (just (var _)) = less

------------------------------------------------------------------------
-- 4. The list's bits, from below, for different names with a common beginning

-- The name begins with these bits.
Under : ID → ID → Set
Under []          i           = ⊤
Under (b ∷ w)     []          = ⊥
Under (false ∷ w) (false ∷ i) = Under w i
Under (true ∷ w)  (true ∷ i)  = Under w i
Under (false ∷ w) (true ∷ i)  = ⊥
Under (true ∷ w)  (false ∷ i) = ⊥

AllUnder : ID → List ID → Set
AllUnder w []       = ⊤
AllUnder w (i ∷ is) = Under w i × AllUnder w is

meets-under : (w i j : ID) → Under w i → Under w j → suc (long w) ≤ meets i j
meets-under []          []          j           p q = tt
meets-under []          (false ∷ i) []          p q = tt
meets-under []          (true ∷ i)  []          p q = tt
meets-under []          (false ∷ i) (false ∷ j) p q = tt
meets-under []          (false ∷ i) (true ∷ j)  p q = tt
meets-under []          (true ∷ i)  (false ∷ j) p q = tt
meets-under []          (true ∷ i)  (true ∷ j)  p q = tt
meets-under (false ∷ w) (false ∷ i) (false ∷ j) p q = meets-under w i j p q
meets-under (true ∷ w)  (true ∷ i)  (true ∷ j)  p q = meets-under w i j p q

-- d + (d + 1) + ..., with n terms: how many names n new keys pass if d stand there already
passed : Nat → Nat → Nat
passed d zero    = 0
passed d (suc n) = d + passed (suc d) n

entry-names : Entries n → List ID
entry-names []             = []
entry-names ((i , _) ∷ es) = i ∷ entry-names es

private
  asked-all : (w i : ID) (es : Entries n) → Under w i → AllUnder w (entry-names es) → means es i ≡ nothing → length es * suc (long w) ≤ asked i es
  asked-all w i []             u us e = tt
  asked-all {n} w i ((j , t) ∷ es) u (v , us) e = +-mono (suc (long w)) (meets i j) (length es * suc (long w)) (asked-on (sameID i j) i es) (meets-under w i j u v) (by (sameID i j) e)
    where
    by : (b : Bool) → pick b t (means es i) ≡ nothing → length es * suc (long w) ≤ asked-on b i es
    by true  ()
    by false e = asked-all w i es u us e

  -- No condition is told exactly if each question finds nothing.
  silent : (m : Nat) (to : Var m → Var n) (w : ID) (es : Entries n) (ks : Keys m) → AllUnder w (entry-names es) → AllUnder w (each-key m ks)
         → size (listed n m to es ks) ≡ 0 → passed (length es) m * suc (long w) ≤ comparing n m to es ks
  silent zero    to w es _        us vs e = tt
  silent {n} (suc m) to w es (i , is) us (v , vs) e = by (means es i) refl
    where
    x = to (inl tt)
    by : (r : Maybe (Term n)) → means es i ≡ r → passed (length es) (suc m) * suc (long w) ≤ asked i es + comparing n m (λ y → to (inr y)) (grown (means es i) i x es) is
    by (just (var y)) q with trans (sym e) (cong (λ r → size (said r x (listed n m (λ y → to (inr y)) (grown r i x es) is))) q)
    ... | ()
    by (just (bit b)) q with trans (sym e) (cong (λ r → size (said r x (listed n m (λ y → to (inr y)) (grown r i x es) is))) q)
    ... | ()
    by nothing        q = subst (_≤ asked i es + comparing n m (λ y → to (inr y)) (grown (means es i) i x es) is) (sym (*-distribʳ (length es) (passed (suc (length es)) m) (suc (long w))))
      (+-mono (length es * suc (long w)) (asked i es) (passed (suc (length es)) m * suc (long w)) _ (asked-all w i es v us q)
        (subst (λ r → passed (suc (length es)) m * suc (long w) ≤ comparing n m (λ y → to (inr y)) (grown r i x es) is) (sym q)
          (silent m _ w ((i , var x) ∷ es) is (v , us) vs (trans (cong (λ r → size (said r x (listed n m (λ y → to (inr y)) (grown r i x es) is))) (sym q)) e))))

  zero-left : (a b : Nat) → a + b ≡ b → a ≡ 0
  zero-left a zero    e = trans (sym (+-zero a)) e
  zero-left a (suc b) e = zero-left a b (down (trans (sym (+-suc a b)) e))
    where
    pred : Nat → Nat
    pred zero    = zero
    pred (suc k) = k
    down : {k l : Nat} → suc k ≡ suc l → k ≡ l
    down e = cong pred e

  begun-names : {m : Nat} (δ : Decisions) → entry-names (begun {m} δ) ≡ names δ
  begun-names []            = refl
  begun-names ((i , _) ∷ δ) = cong (i ∷_) (begun-names δ)

-- EVERY PAIR COSTS THE COMMON BITS if all n keys are open and different: `need` counts the different
-- open ones. The decided names count too.
listing-≥ : (w : ID) (n : Nat) (δ : Decisions) (ks : Keys n) → need n δ ks ≡ n → AllUnder w (names δ) → AllUnder w (each-key n ks)
          → passed (length δ) n * suc (long w) ≤ listing n δ ks
listing-≥ w n δ ks e us vs = subst (λ k → passed k n * suc (long w) ≤ listing n δ ks) (begun-long {n} δ)
  (silent n (λ x → x) w (begun δ) ks (subst (AllUnder w) (sym (begun-names δ)) us) vs none-told)
  where
  none-told : size (listed n n (λ x → x) (begun δ) ks) ≡ 0
  none-told = trans (cong size (sym (told-listed n δ ks))) (zero-left (size (told n δ ks)) n (trans (cong (size (told n δ ks) +_) (sym e)) (number n δ ks)))

------------------------------------------------------------------------
-- 5. A threshold in bits. With L for the longest name and w for the common beginning, the index
-- looks at 3 (L + 1) bits for each name at most, and the list at |w| + 1 for each pair at least.

private
  double-≤ : (L : Nat) (i : ID) → long i ≤ L → twice-long i ≤ 2 * suc L
  double-≤ L i p = subst (twice-long i ≤_) (cong (suc L +_) (sym (+-zero (suc L)))) (+-mono (suc (long i)) (suc L) (long i) (suc L) p (≤-suc (long i) L p))

  totals-≤ : (g : ID → Nat) (L c : Nat) → ((i : ID) → long i ≤ L → g i ≤ c) → (is : List ID) → Within L is → total g is ≤ length is * c
  totals-≤ g L c h []       _       = tt
  totals-≤ g L c h (i ∷ is) (p , w) = +-mono (g i) c (total g is) (length is * c) (h i p) (totals-≤ g L c h is w)

  open-within : (L n : Nat) (s : ID → Bool) (ks : Keys n) → Within L (each-key n ks) → Within L (open-keys n s ks)
  open-within L zero    s _        _       = tt
  open-within L (suc n) s (i , is) (p , w) = by (s i)
    where
    by : (b : Bool) → Within L (open-keysC b n s i is)
    by true  = open-within L n s is w
    by false = p , open-within L n _ is w

  each-count : (n : Nat) (ks : Keys n) → length (each-key n ks) ≡ n
  each-count zero    _        = refl
  each-count (suc n) (_ , is) = cong suc (each-count n is)

  names-count : (δ : Decisions) → length (names δ) ≡ length δ
  names-count []      = refl
  names-count (_ ∷ δ) = cong suc (names-count δ)

-- With e different open keys
indexing-within : (L n : Nat) (δ : Decisions) (ks : Keys n) → Within L (names δ) → Within L (each-key n ks)
                → indexing n δ ks ≤ length δ * (2 * suc L) + (n * suc L + need n δ ks * (2 * suc L))
indexing-within L n δ ks u v = ≤-trans (indexing n δ ks) (index-bits n δ ks) _ (indexing-≤ n δ ks)
  (+-mono (total twice-long (names δ)) _ _ _ (subst (λ k → total twice-long (names δ) ≤ k * (2 * suc L)) (names-count δ) (totals-≤ twice-long L _ (double-≤ L) (names δ) u))
    (+-mono (total (λ i → suc (long i)) (each-key n ks)) _ _ _ (subst (λ k → total (λ i → suc (long i)) (each-key n ks) ≤ k * suc L) (each-count n ks) (total-≤ L (each-key n ks) v))
      (totals-≤ twice-long L _ (double-≤ L) (open-keys n (shut δ) ks) (open-within L n (shut δ) ks v))))

-- For different open keys, whatever was decided
index-wins : (w : ID) (L n : Nat) (δ : Decisions) (ks : Keys n) → need n δ ks ≡ n → AllUnder w (names δ) → AllUnder w (each-key n ks) → Within L (names δ) → Within L (each-key n ks)
           → length δ * (2 * suc L) + (n * suc L + n * (2 * suc L)) ≤ passed (length δ) n * suc (long w) → indexing n δ ks ≤ listing n δ ks
index-wins w L n δ ks e us vs u v h = ≤-trans (indexing n δ ks) (length δ * (2 * suc L) + (n * suc L + n * (2 * suc L))) (listing n δ ks)
  (subst (λ k → indexing n δ ks ≤ length δ * (2 * suc L) + (n * suc L + k * (2 * suc L))) e (indexing-within L n δ ks u v))
  (≤-trans (length δ * (2 * suc L) + (n * suc L + n * (2 * suc L))) (passed (length δ) n * suc (long w)) (listing n δ ks) h (listing-≥ w n δ ks e us vs))

private
  -- Twice the pairs of n + 1 names
  pairs : (n d : Nat) → passed d (suc n) + passed d (suc n) ≡ suc n * (d + d + n)
  pairs zero    d = trans (cong (λ k → k + k) (+-zero d)) (trans (sym (+-zero (d + d))) (sym (trans (+-zero (d + d + 0)) refl)))
  pairs (suc n) d = trans (swap d (passed (suc d) (suc n))) (trans (cong (d + d +_) (pairs n (suc d))) (trans (cong (d + d +_) (cong (suc n *_) inner)) (last (d + d))))
    where
    swap : (a b : Nat) → (a + b) + (a + b) ≡ (a + a) + (b + b)
    swap a b = +-swap a b a b
    inner : suc d + suc d + n ≡ suc (d + d + suc n)
    inner = cong suc (trans (cong (_+ n) (+-suc d d)) (sym (+-suc (d + d) n)))
    last : (e : Nat) → e + suc n * suc (e + suc n) ≡ suc (suc n) * (e + suc n)
    last e = trans (cong (e +_) (*-suc (suc n) (e + suc n))) (sym (+-assoc e (suc n) (suc n * (e + suc n))))

  half : (a b : Nat) → a + a ≤ b + b → a ≤ b
  half zero    b       h = tt
  half (suc a) zero    ()
  half (suc a) (suc b) h = half a b (down (subst (λ k → k ≤ b + suc b) (+-suc a a) h))
    where
    down : suc (a + a) ≤ b + suc b → a + a ≤ b + b
    down h = subst (suc (a + a) ≤_) (+-suc b b) h

-- Without decisions: n + 1 different names are enough if 6 (L + 1) ≤ n (|w| + 1). So with common
-- beginnings of nearly the whole length, eight names are.
enough-names : (w : ID) (L n : Nat) (ks : Keys (suc n)) → need (suc n) [] ks ≡ suc n → AllUnder w (each-key (suc n) ks) → Within L (each-key (suc n) ks)
             → 6 * suc L ≤ n * suc (long w) → indexing (suc n) [] ks ≤ listing (suc n) [] ks
enough-names w L n ks e vs v h = index-wins w L (suc n) [] ks e tt vs tt v (half (suc n * l + suc n * (2 * l)) T (subst (_≤ T + T) (sym left) (subst (suc n * (6 * suc L) ≤_) (sym right) (times-mono (suc n) (suc n) (6 * suc L) (n * suc (long w)) (≤-refl (suc n)) h))))
  where
  l = suc L
  T = passed 0 (suc n) * suc (long w)
  right : T + T ≡ suc n * (n * suc (long w))
  right = trans (sym (*-distribʳ (passed 0 (suc n)) (passed 0 (suc n)) (suc (long w)))) (trans (cong (_* suc (long w)) (pairs n 0)) (*-assoc (suc n) n (suc (long w))))
  left : (suc n * l + suc n * (2 * l)) + (suc n * l + suc n * (2 * l)) ≡ suc n * (6 * l)
  left = trans (cong (λ k → k + k) (sym (*-distribˡ (suc n) l (2 * l)))) (trans (sym (*-distribˡ (suc n) (3 * l) (3 * l))) (cong (suc n *_) (sym (*-distribʳ 3 3 l))))

------------------------------------------------------------------------
-- 6. Where the list isn't beaten: one or two positions, and one key for all of them

private
  meets-sym : (i j : ID) → meets i j ≡ meets j i
  meets-sym []          []          = refl
  meets-sym []          (false ∷ j) = refl
  meets-sym []          (true ∷ j)  = refl
  meets-sym (false ∷ i) []          = refl
  meets-sym (true ∷ i)  []          = refl
  meets-sym (false ∷ i) (false ∷ j) = cong suc (meets-sym i j)
  meets-sym (true ∷ i)  (true ∷ j)  = cong suc (meets-sym i j)
  meets-sym (false ∷ i) (true ∷ j)  = refl
  meets-sym (true ∷ i)  (false ∷ j) = refl

  no-more : (b : Bool) (i : ID) → asked-on {n} b i [] ≡ 0
  no-more true  i = refl
  no-more false i = refl

  no-side : {V : Set} (M : Meet) → comparedM {V} M leaf leaf ≡ 0
  no-side same             = refl
  no-side (beyond false _) = refl
  no-side (beyond true _)  = refl
  no-side (inside _ _)     = refl
  no-side (apart _ _ _)    = refl

-- For two positions the list has one comparison, and the index the same one before it writes.
two-positions : (i j : ID) → listing 2 [] (i , j , tt) ≤ indexing 2 [] (i , j , tt)
two-positions i j = +-mono (asked j es) (compared T j + 0) 0 (spent-second (at T j)) (subst (asked j es ≤_) (sym (+-zero (compared T j))) one) tt
  where
  es : Entries 2
  es = (i , var (inl tt)) ∷ []
  T : Index 2
  T = put i (var (inl tt)) leaf
  spent-second : Maybe (Term 2) → Nat
  spent-second r = if-new (λ i T → written T i) r j T + 0
  one : asked j es ≤ compared T j
  one = ≤-by (trans (cong (meets j i +_) (no-more (sameID j i) j)) (trans (cong (_+ 0) (meets-sym j i)) (cong (meets i j +_) (sym (no-side (meet i j))))))

-- For one key, however often it comes, the two look at the same number of bits.
copies : (n : Nat) → ID → Keys n
copies zero    i = tt
copies (suc n) i = i , copies n i

one-key : (n : Nat) (i : ID) → listing n [] (copies n i) ≡ indexing n [] (copies n i)
one-key zero    i = refl
one-key (suc n) i = by n (λ x → inr x)
  where
  x : Var (suc n)
  x = inl tt
  es : Entries (suc n)
  es = (i , var x) ∷ []
  T : Index (suc n)
  T = put i (var x) leaf
  here : means es i ≡ just (var x)
  here = cong (λ b → pick b (var x) nothing) (sameID-refl i)
  there : at T i ≡ just (var x)
  there = trans (at-put i (var x) leaf i) (cong (λ b → newest b (var x) nothing) (sameID-refl i))
  by : (m : Nat) (to : Var m → Var (suc n)) → comparing (suc n) m to es (copies m i) ≡ spent (λ _ i T → compared T i) m to T (copies m i) + spent (if-new (λ i T → written T i)) m to T (copies m i)
  by zero    to = refl
  by (suc m) to = trans (cong (λ r → asked i es + comparing (suc n) m (λ y → to (inr y)) (grown r i (to (inl tt)) es) (copies m i)) here)
    (trans (cong (asked i es +_) (by m (λ y → to (inr y))))
    (trans (cong (_+ (rest-asked T + rest-written T)) step) (trans (sym (+-assoc (compared T i) (rest-asked T) (rest-written T)))
      (cong (λ r → (compared T i + rest-asked (learn r i (to (inl tt)) T)) + (if-new (λ i T → written T i) r i T + rest-written (learn r i (to (inl tt)) T))) (sym there)))))
    where
    rest-asked rest-written : Index (suc n) → Nat
    rest-asked   T = spent (λ _ i T → compared T i) m (λ y → to (inr y)) T (copies m i)
    rest-written T = spent (if-new (λ i T → written T i)) m (λ y → to (inr y)) T (copies m i)
    step : asked i es ≡ compared T i
    step = trans (cong (meets i i +_) (no-more (sameID i i) i)) (cong (meets i i +_) (sym (no-side (meet i i))))
