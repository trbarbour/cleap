{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38N: which numbers a codec reads a value from.
--
-- * `Exact`: only from those that it writes for it. Numbers, bits, lists, pairs, decisions, places and references are like this. CA32I's plans aren't,
--   since any size in front that isn't too small will do.
-- * `Tells`: a test says if they are. For any codec the value's own numbers can be made again and compared (`for-any`). For a pair whose second part is
--   exact, the first part is enough (`first-part`). So for a shared text the header is enough (`header-tells`), however many places and references follow.
module CA38N.Exact where

open import Agda.Builtin.Nat using (_==_)
open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import CA22B.Text using (both-true ; same-number ; itself)
open import CA32I.Codec
open import CA33I.Together using (Bundle ; bundle ; Spot ; spot ; Header ; headers ; one-spot) renaming (format to bundles)
open import CA34T.Once using (Shared ; Reference ; reference ; format)
open import CA38N.Decoder using (begins ; whole-front ; header-front)

private variable
  A B X Y : Set

Exact : Codec X → Set
Exact {X} c = (ns : List Nat) (x : X) (ms : List Nat) → get c ns ≡ just (x , ms) → ns ≡ put c x ms

record Tells (c : Codec X) (check : X → List Nat → Bool) : Set where
  constructor tells
  field
    enough : (ns : List Nat) (x : X) (ms : List Nat) → get c ns ≡ just (x , ms) → check x ns ≡ true → ns ≡ put c x ms
    passed : (x : X) (ms : List Nat) → check x (put c x ms) ≡ true
open Tells public

private
  -- What came before, if something came after
  earlier : (m : Maybe A) (k : A → Maybe B) {b : B} → (m then k) ≡ just b → Σ A λ a → (m ≡ just a) × (k a ≡ just b)
  earlier nothing  k ()
  earlier (just a) k e = a , (refl , e)

  apart : {x y : X} {ms ns : List Nat} → just (x , ms) ≡ just (y , ns) → (x ≡ y) × (ms ≡ ns)
  apart e = cong fst (once e) , cong snd (once e)

  rest-is : {x y : X} {ms ns : List Nat} → just (x , ms) ≡ just (y , ns) → ms ≡ ns
  rest-is e = cong snd (once e)

------------------------------------------------------------------------
-- 1. Exact codecs

number-exact : Exact number
number-exact []       x ms ()
number-exact (n ∷ ns) x ms e with apart e
... | refl , refl = refl

both-exact : {c : Codec X} {d : Codec Y} → Exact c → Exact d → Exact (c and d)
both-exact {c = c} {d = d} c! d! ns (x , y) ms e with earlier (get c ns) _ e
... | (x′ , ks) , (p , q) with earlier (get d ks) _ q
...   | (y′ , ms′) , (r , last) with cong fst (fst (apart last)) | cong snd (fst (apart last)) | snd (apart last)
...     | refl | refl | refl = trans (c! ns x ks p) (cong (put c x) (d! ks y ms r))

through-exact : (to : X → Y) (from : Y → Maybe X) (back : (x : X) → from (to x) ≡ just x) {c : Codec Y} → ((y : Y) (x : X) → from y ≡ just x → y ≡ to x) →
                Exact c → Exact (through to from back c)
through-exact to from back {c} there c! ns x ms e with earlier (get c ns) _ e
... | (y , ks) , (p , q) with earlier (from y) _ q
...   | x′ , (r , last) with apart last
...     | refl , refl = trans (c! ns y ks p) (cong (λ y → put c y ks) (there y x r))

-- How many there are is written in front, and it is how many are read.
listed-exact : {c : Codec X} → Exact c → Exact (listed c)
listed-exact         c! []       xs ms ()
listed-exact {X} {c} c! (n ∷ ns) = by n ns
  where
  first : List Nat → Nat
  first []      = 0
  first (n ∷ _) = n
  rest : List Nat → List Nat
  rest []       = []
  rest (_ ∷ ns) = ns
  one-more : (n : Nat) (ns : List Nat) → get (listed c) (suc n ∷ ns) ≡ (get c ns then λ (x , ks) → get (listed c) (n ∷ ks) then λ (xs , ms) → just (x ∷ xs , ms))
  one-more n ns with get c ns
  ... | nothing       = refl
  ... | just (x , ks) with get (times n c) ks
  ...   | nothing = refl
  ...   | just _  = refl
  by : (n : Nat) (ns : List Nat) (xs : List X) (ms : List Nat) → get (listed c) (n ∷ ns) ≡ just (xs , ms) → n ∷ ns ≡ put (listed c) xs ms
  by zero    ns xs ms e with apart e
  ... | refl , refl = refl
  by (suc n) ns xs ms e with earlier (get c ns) _ (trans (sym (one-more n ns)) e)
  ... | (x , ks) , (p , q) with earlier (get (listed c) (n ∷ ks)) _ q
  ...   | (ys , ms′) , (r , last) with apart last
  ...     | refl , refl = trans (cong (suc n ∷_) (c! ns x ks p)) (cong (λ ls → suc (first ls) ∷ put c x (rest ls)) (by n ks ys ms r))

bit-exact : Exact one-bit
bit-exact []                 b ms ()
bit-exact (0 ∷ ns)           b ms e with apart e
... | refl , refl = refl
bit-exact (1 ∷ ns)           b ms e with apart e
... | refl , refl = refl
bit-exact (suc (suc _) ∷ ns) b ms ()

name-exact : Exact name
name-exact = listed-exact bit-exact

decisions-exact : Exact decisions
decisions-exact = listed-exact (both-exact {c = name} {d = one-bit} name-exact bit-exact)

spot-exact : Exact one-spot
spot-exact = through-exact _ (λ (π , bs) → just (spot π bs)) (λ _ → refl) {decisions and listed one-bit} (λ _ _ e → cong (λ (spot π bs) → π , bs) (once e)) (both-exact {c = decisions} {d = name} decisions-exact name-exact)

reference-exact : Exact reference
reference-exact []           i ms ()
reference-exact (zero ∷ ns)  i ms e with apart e
... | refl , refl = refl
reference-exact (suc n ∷ ns) i ms e with apart e
... | refl , refl = refl

------------------------------------------------------------------------
-- 2. Tests

private
  in-front : (ms ns : List Nat) → begins ms ns ≡ true → Σ (List Nat) λ rest → ns ≡ ms ++ rest
  in-front []       ns       _ = ns , refl
  in-front (_ ∷ _)  []       ()
  in-front (m ∷ ms) (n ∷ ns) e = fst more , trans (cong (_∷ ns) (sym (same-number m n (fst (both-true e))))) (cong (m ∷_) (snd more))
    where
    more = in-front ms ns (snd (both-true {m == n} e))

  begun : (ms ns : List Nat) → begins ms (ms ++ ns) ≡ true
  begun []       ns = refl
  begun (m ∷ ms) ns = trans (cong (_&& begins ms (ms ++ ns)) (itself m)) (begun ms ns)

for-any : (c : Codec X) → Tells c (whole-front c)
for-any c = tells all λ x ms → subst (λ ns → begins (put c x []) ns ≡ true) (sym (front c x ms)) (begun (put c x []) ms)
  where
  all : (ns : List Nat) (x : _) (ms : List Nat) → get c ns ≡ just (x , ms) → whole-front c x ns ≡ true → ns ≡ put c x ms
  all ns x ms e h = trans its-own (cong (put c x) (rest-is (trans (sym (right c x rest)) (trans (cong (get c) (sym its-own)) e))))
    where
    rest    = fst (in-front (put c x []) ns h)
    its-own : ns ≡ put c x rest
    its-own = trans (snd (in-front (put c x []) ns h)) (sym (front c x rest))

first-part : {c : Codec X} {d : Codec Y} {check : X → List Nat → Bool} → Tells c check → Exact d → Tells (c and d) (λ (x , _) → check x)
first-part {c = c} {d} {check} t d! = tells all λ (x , y) ms → passed t x (put d y ms)
  where
  all : (ns : List Nat) (z : _) (ms : List Nat) → get (c and d) ns ≡ just (z , ms) → check (fst z) ns ≡ true → ns ≡ put (c and d) z ms
  all ns (x , y) ms e h with earlier (get c ns) _ e
  ... | (x′ , ks) , (p , q) with earlier (get d ks) _ q
  ...   | (y′ , ms′) , (r , last) with cong fst (fst (apart last)) | cong snd (fst (apart last)) | snd (apart last)
  ...     | refl | refl | refl = trans (enough t ns x ks p h) (cong (put c x) (d! ks y ms r))

through-tells : (to : X → Y) (from : Y → Maybe X) (back : (x : X) → from (to x) ≡ just x) {c : Codec Y} {check : Y → List Nat → Bool} →
                ((y : Y) (x : X) → from y ≡ just x → y ≡ to x) → Tells c check → Tells (through to from back c) (λ x → check (to x))
through-tells to from back {c} {check} there t = tells all λ x ms → passed t (to x) ms
  where
  all : (ns : List Nat) (x : _) (ms : List Nat) → get (through to from back c) ns ≡ just (x , ms) → check (to x) ns ≡ true → ns ≡ put c (to x) ms
  all ns x ms e h with earlier (get c ns) _ e
  ... | (y , ks) , (p , q) with earlier (from y) _ q
  ...   | x′ , (r , last) with apart last
  ...     | refl , refl with there y x r
  ...       | refl = enough t ns y ks p h

-- For a shared text the header is enough.
header-tells : Tells format header-front
header-tells = first-part {c = bundles} {d = listed reference}
  (through-tells _ (λ (h , zs) → just (bundle h zs)) (λ _ → refl) {headers and listed one-spot} (λ _ _ e → cong (λ (bundle h zs) → h , zs) (once e)) (first-part {c = headers} {d = listed one-spot} (for-any headers) (listed-exact spot-exact)))
  (listed-exact reference-exact)
