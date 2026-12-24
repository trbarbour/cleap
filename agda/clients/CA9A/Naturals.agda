{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA9A, part 3. Natural numbers by their universal property: the initial type with a point and an endomap.
--
-- Initiality of the binary numerals is proved on the numerals themselves. Peano numbers occur nowhere in that proof, so
-- deriving the equivalence of the two from initiality isn't circular.
module CA9A.Naturals where

open import Kics.Base
open import Kics.Bag using (_≅_; sym; trans; cong)
open import CA9A.Canonical

record Algebra : Set₁ where
  constructor algebra
  field
    Carrier : Set
    point : Carrier
    step  : Carrier → Carrier
open Algebra public

record Hom (N T : Algebra) (h : Carrier N → Carrier T) : Set where
  constructor hom
  field
    at-point : h (point N) ≡ point T
    at-step  : (n : Carrier N) → h (step N n) ≡ step T (h n)
open Hom public

-- Among all algebras whose carrier is in `Set`. Uniqueness is of the function, pointwise; nothing is said about the
-- evidence in `Hom` (CA9A.Structured compares the two).
record Initial (N : Algebra) : Set₁ where
  field
    iterate     : (T : Algebra) → Carrier N → Carrier T
    iterate-hom : (T : Algebra) → Hom N T (iterate T)
    only        : (T : Algebra) (h : Carrier N → Carrier T) → Hom N T h → (n : Carrier N) → h n ≡ iterate T n
open Initial public

-- The objects compared are algebras with a proof of initiality.
record Numbers : Set₁ where
  constructor numbers
  field
    alg     : Algebra
    initial : Initial alg
open Numbers public

numbering : Canonical Numbers (λ P → Carrier (alg P))
numbering = record
  { Preserves    = λ P Q → Hom (alg P) (alg Q)
  ; preserves-id = λ P → hom refl (λ _ → refl)
  ; preserves-∘  = λ P Q R {f} {g} p q →
      hom (trans (cong g (at-point p)) (at-point q)) (λ n → trans (cong g (at-step p n)) (at-step q (f n)))
  ; compare      = λ P Q → iterate (initial P) (alg Q)
  ; preserved    = λ P Q → iterate-hom (initial P) (alg Q)
  ; unique       = λ P Q {f} {g} p q n →
      trans (only (initial P) (alg Q) f p n) (sym (only (initial P) (alg Q) g q n))
  }

open Canonical numbering public using () renaming
  (compare to recode; justify to recode-justify; composite to recode-composite; round-trip to recode-round-trip;
   comparison to recoding)

------------------------------------------------------------------------
-- Peano numbers

peano : Algebra
peano = algebra Nat zero suc

peano-initial : Initial peano
peano-initial = record { iterate = it ; iterate-hom = λ T → hom refl (λ _ → refl) ; only = one }
  where
  it : (T : Algebra) → Nat → Carrier T
  it T zero    = point T
  it T (suc n) = step T (it T n)
  one : (T : Algebra) (h : Nat → Carrier T) → Hom peano T h → (n : Nat) → h n ≡ it T n
  one T h p zero    = at-point p
  one T h p (suc n) = trans (at-step p n) (cong (step T) (one T h p n))

------------------------------------------------------------------------
-- Bijective binary numerals, the least digit first: the digits are 1 and 2, so each number has one spelling.

data Bin : Set where
  e       : Bin
  one two : Bin → Bin        -- 2n + 1 and 2n + 2

inc : Bin → Bin
inc e       = one e
inc (one b) = two b
inc (two b) = one (inc b)

binary : Algebra
binary = algebra Bin e inc

-- The algebra whose step is two steps. A digit reads the rest of the numeral in it.
twice : Algebra → Algebra
twice T = algebra (Carrier T) (point T) (λ x → step T (step T x))

double : Bin → Bin
double e       = e
double (one b) = two (double b)
double (two b) = two (one b)

inc-double : (b : Bin) → inc (double b) ≡ one b
inc-double e       = refl
inc-double (one b) = cong one (inc-double b)
inc-double (two b) = refl

double-inc : (b : Bin) → double (inc b) ≡ inc (inc (double b))
double-inc e       = refl
double-inc (one b) = sym (cong two (inc-double b))
double-inc (two b) = cong two (trans (double-inc b) (cong inc (inc-double b)))

binary-initial : Initial binary
binary-initial = record { iterate = it ; iterate-hom = λ T → hom refl (it-inc T) ; only = single }
  where
  it : (T : Algebra) → Bin → Carrier T
  it T e       = point T
  it T (one b) = step T (it (twice T) b)
  it T (two b) = step T (step T (it (twice T) b))

  it-inc : (T : Algebra) (b : Bin) → it T (inc b) ≡ step T (it T b)
  it-inc T e       = refl
  it-inc T (one b) = refl
  it-inc T (two b) = cong (step T) (it-inc (twice T) b)

  -- Doubling first turns a homomorphism to T into one to `twice T`.
  doubled : (T : Algebra) (h : Bin → Carrier T) → Hom binary T h → Hom binary (twice T) (λ b → h (double b))
  doubled T h p = hom (at-point p) λ b →
    trans (cong h (double-inc b)) (trans (at-step p (inc (double b))) (cong (step T) (at-step p (double b))))

  at-one : (T : Algebra) (h : Bin → Carrier T) → Hom binary T h → (b : Bin) → h (one b) ≡ step T (h (double b))
  at-one T h p b = trans (cong h (sym (inc-double b))) (at-step p (double b))

  single : (T : Algebra) (h : Bin → Carrier T) → Hom binary T h → (b : Bin) → h b ≡ it T b
  single T h p e       = at-point p
  single T h p (one b) = trans (at-one T h p b) (cong (step T) (single (twice T) _ (doubled T h p) b))
  single T h p (two b) = trans (at-step p (one b))
    (cong (step T) (trans (at-one T h p b) (cong (step T) (single (twice T) _ (doubled T h p) b))))

------------------------------------------------------------------------
-- The comparisons, with their inverse laws

peanos binaries : Numbers
peanos   = numbers peano  peano-initial
binaries = numbers binary binary-initial

toBin : Nat → Bin
toBin = recode peanos binaries

toNat : Bin → Nat
toNat = recode binaries peanos

nat≅bin : Nat ≅ Bin
nat≅bin = recoding peanos binaries

------------------------------------------------------------------------
-- A decoder and an encoder written directly

decode : Bin → Nat
decode e       = 0
decode (one b) = suc (decode b + decode b)
decode (two b) = suc (suc (decode b + decode b))

+-suc : (m n : Nat) → m + suc n ≡ suc (m + n)
+-suc zero    n = refl
+-suc (suc m) n = cong suc (+-suc m n)

decode-derived : (b : Bin) → decode b ≡ toNat b
decode-derived = recode-justify binaries peanos decode (hom refl at-inc)
  where
  at-inc : (b : Bin) → decode (inc b) ≡ suc (decode b)
  at-inc e       = refl
  at-inc (one b) = refl
  at-inc (two b) = trans (cong (λ n → suc (n + n)) (at-inc b)) (cong (λ n → suc (suc n)) (+-suc (decode b) (decode b)))

-- The encoder takes off one digit at a time. `split n` is that digit with what is left: n = 0, 2k + 1 or 2k + 2.
data Split : Set where
  none      : Split
  odd even  : Nat → Split

next : Split → Split
next none     = odd 0
next (odd k)  = even k
next (even k) = odd (suc k)

split : Nat → Split
split zero    = none
split (suc n) = next (split n)

digits : Nat → Split → (Nat → Bin) → Bin
digits n none     rest = e
digits n (odd k)  rest = one (rest k)
digits n (even k) rest = two (rest k)

encodeIn : (fuel : Nat) → Nat → Bin
encodeIn zero    n = e
encodeIn (suc f) n = digits n (split n) (encodeIn f)

encode : Nat → Bin
encode n = encodeIn n n

infix 4 _≤_
_≤_ : Nat → Nat → Set
zero  ≤ n     = ⊤
suc m ≤ zero  = ⊥
suc m ≤ suc n = m ≤ n

≤-trans : (a b c : Nat) → a ≤ b → b ≤ c → a ≤ c
≤-trans zero    b       c       p q = tt
≤-trans (suc a) (suc b) (suc c) p q = ≤-trans a b c p q

≤-up : (a b : Nat) → a ≤ b → a ≤ suc b
≤-up zero    b       p = tt
≤-up (suc a) (suc b) p = ≤-up a b p

≤-refl : (a : Nat) → a ≤ a
≤-refl zero    = tt
≤-refl (suc a) = ≤-refl a

-- What is left is smaller, so the fuel lasts.
Left : Nat → Split → Set
Left n none     = ⊤
Left n (odd k)  = suc k ≤ n
Left n (even k) = suc k ≤ n

left-smaller : (n : Nat) → Left n (split n)
left-smaller zero = tt
left-smaller (suc n) with split n | left-smaller n
... | none   | _ = tt
... | odd k  | p = ≤-up (suc k) n p
... | even k | p = p

empty : (f : Nat) → encodeIn f 0 ≡ e
empty zero    = refl
empty (suc f) = refl

-- Enough fuel is enough, and then the encoder preserves the successor.
encodeIn-suc : (f n : Nat) → suc n ≤ f → encodeIn f (suc n) ≡ inc (encodeIn f n)
encodeIn-suc (suc f) n p with split n | left-smaller n
... | none   | _ = cong one (empty f)
... | odd k  | _ = refl
... | even k | q = cong one (encodeIn-suc f k (≤-trans (suc k) n f q p))

more-fuel : (f g n : Nat) → n ≤ f → n ≤ g → encodeIn f n ≡ encodeIn g n
more-fuel zero    g       zero    p q = sym (empty g)
more-fuel (suc f) g       zero    p q = sym (empty g)
more-fuel f       g       (suc n) p q = trans (encodeIn-suc f n p)
  (trans (cong inc (more-fuel f g n (weaker n f p) (weaker n g q))) (sym (encodeIn-suc g n q)))
  where
  weaker : (a b : Nat) → suc a ≤ b → a ≤ b
  weaker a (suc b) p = ≤-up a b p

encode-derived : (n : Nat) → encode n ≡ toBin n
encode-derived = recode-justify peanos binaries encode (hom refl λ n →
  trans (encodeIn-suc (suc n) n (≤-refl n)) (cong inc (more-fuel (suc n) n n (≤-up n n (≤-refl n)) (≤-refl n))))

-- So the direct pair is a pair of inverses, with no induction of its own.
decode-encode : (n : Nat) → decode (encode n) ≡ n
decode-encode n = trans (decode-derived (encode n))
  (trans (cong toNat (encode-derived n)) (recode-round-trip peanos binaries n))

encode-decode : (b : Bin) → encode (decode b) ≡ b
encode-decode b = trans (encode-derived (decode b))
  (trans (cong toBin (decode-derived b)) (recode-round-trip binaries peanos b))

------------------------------------------------------------------------
-- The second client: addition, characterised by its recursion in the first argument.

record IsPlus (P : Numbers) (plus : Carrier (alg P) → Carrier (alg P) → Carrier (alg P)) : Set where
  constructor is-plus
  field
    plus-point : (n : Carrier (alg P)) → plus (point (alg P)) n ≡ n
    plus-step  : (m n : Carrier (alg P)) → plus (step (alg P) m) n ≡ step (alg P) (plus m n)
open IsPlus public

-- Any two additions correspond under the comparison.
plus-agrees : (P Q : Numbers) {plusP : Carrier (alg P) → Carrier (alg P) → Carrier (alg P)}
              {plusQ : Carrier (alg Q) → Carrier (alg Q) → Carrier (alg Q)} → IsPlus P plusP → IsPlus Q plusQ
            → (m n : Carrier (alg P)) → recode P Q (plusP m n) ≡ plusQ (recode P Q m) (recode P Q n)
plus-agrees P Q {plusP} {plusQ} p q m n =
  trans (only (initial P) from-n _ sum-first m) (sym (only (initial P) from-n _ sum-last m))
  where
  c = iterate-hom (initial P) (alg Q)
  from-n : Algebra
  from-n = algebra (Carrier (alg Q)) (recode P Q n) (step (alg Q))
  sum-first : Hom (alg P) from-n (λ m → recode P Q (plusP m n))
  sum-first = hom (cong (recode P Q) (plus-point p n))
                  (λ m → trans (cong (recode P Q) (plus-step p m n)) (at-step c (plusP m n)))
  sum-last : Hom (alg P) from-n (λ m → plusQ (recode P Q m) (recode P Q n))
  sum-last = hom (trans (cong (λ z → plusQ z (recode P Q n)) (at-point c)) (plus-point q (recode P Q n)))
                 (λ m → trans (cong (λ z → plusQ z (recode P Q n)) (at-step c m)) (plus-step q (recode P Q m) (recode P Q n)))

-- Native addition works digit by digit.
infixl 6 _⊕_
_⊕_ : Bin → Bin → Bin
e     ⊕ c     = c
one b ⊕ e     = one b
two b ⊕ e     = two b
one b ⊕ one c = two (b ⊕ c)
one b ⊕ two c = one (inc (b ⊕ c))
two b ⊕ one c = one (inc (b ⊕ c))
two b ⊕ two c = two (inc (b ⊕ c))

⊕-step : (b c : Bin) → inc b ⊕ c ≡ inc (b ⊕ c)
⊕-step e       e       = refl
⊕-step e       (one c) = refl
⊕-step e       (two c) = refl
⊕-step (one b) e       = refl
⊕-step (one b) (one c) = refl
⊕-step (one b) (two c) = refl
⊕-step (two b) e       = refl
⊕-step (two b) (one c) = cong two (⊕-step b c)
⊕-step (two b) (two c) = cong (λ x → one (inc x)) (⊕-step b c)

nat-plus : IsPlus peanos _+_
nat-plus = is-plus (λ _ → refl) (λ _ _ → refl)

bin-plus : IsPlus binaries _⊕_
bin-plus = is-plus (λ _ → refl) ⊕-step

toBin-+ : (m n : Nat) → toBin (m + n) ≡ toBin m ⊕ toBin n
toBin-+ = plus-agrees peanos binaries nat-plus bin-plus

toNat-⊕ : (b c : Bin) → toNat (b ⊕ c) ≡ toNat b + toNat c
toNat-⊕ = plus-agrees binaries peanos bin-plus nat-plus

------------------------------------------------------------------------
-- Digits 0 and 1 with leading zeros allowed: `end` and `o end` both spell zero.

data Raw : Set where
  end : Raw
  o i : Raw → Raw            -- 2n and 2n + 1

up : Raw → Raw
up end   = i end
up (o r) = i r
up (i r) = o (up r)

raw : Algebra
raw = algebra Raw end up

value : Raw → Nat
value end   = 0
value (o r) = value r + value r
value (i r) = suc (value r + value r)

-- Decoding still preserves zero and successor, and a fixed encoder is still undone by it ...
value-hom : Hom raw peano value
value-hom = hom refl at-up
  where
  at-up : (r : Raw) → value (up r) ≡ suc (value r)
  at-up end   = refl
  at-up (o r) = refl
  at-up (i r) = trans (cong (λ n → n + n) (at-up r)) (cong suc (+-suc (value r) (value r)))

spell : Nat → Raw
spell = iterate peano-initial raw

value-spell : (n : Nat) → value (spell n) ≡ n
value-spell n = trans
  (only peano-initial peano (λ n → value (spell n)) (hom refl (λ n → at-step value-hom (spell n))) n)
  (sym (only peano-initial peano (λ n → n) (hom refl (λ _ → refl)) n))

-- ... but no encoder at all restores the spelling,
raw-no-encoder : (enc : Nat → Raw) → ((r : Raw) → enc (value r) ≡ r) → ⊥
raw-no-encoder enc back with trans (sym (back end)) (back (o end))
... | ()

-- and uniqueness fails: these two homomorphisms differ at the second spelling of zero.
flag : Algebra
flag = algebra Bool false (λ _ → true)

positive written : Raw → Bool
positive end   = false
positive (o r) = positive r
positive (i r) = true
written end    = false
written (o r)  = true
written (i r)  = true

positive-hom : Hom raw flag positive
positive-hom = hom refl at-up
  where
  at-up : (r : Raw) → positive (up r) ≡ true
  at-up end   = refl
  at-up (o r) = refl
  at-up (i r) = at-up r

written-hom : Hom raw flag written
written-hom = hom refl λ { end → refl ; (o r) → refl ; (i r) → refl }

raw-not-initial : Initial raw → ⊥
raw-not-initial init with trans (only init flag positive positive-hom (o end)) (sym (only init flag written written-hom (o end)))
... | ()

------------------------------------------------------------------------
-- What computes: closed runs, by `refl`

toBin-11 : toBin 11 ≡ one (one (two e))
toBin-11 = refl

encode-11 : encode 11 ≡ toBin 11
encode-11 = refl

toNat-11 : toNat (one (one (two e))) ≡ 11
toNat-11 = refl

sum-by-digits : toNat (toBin 11 ⊕ toBin 6) ≡ 17
sum-by-digits = refl
