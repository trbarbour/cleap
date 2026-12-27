{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27A, the family for every length: the keys of `mostly n 2`, both key lists, and
-- the hints of the guard `1 = y + y + x`.
module CA27A.Family where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run)
open import Kics.Types
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; _▸_; nat; here; there)
open import Search.Programs using (numᴸ)
open import CA15E.Assignments using (Assignment)
open import CA15E.Sound using (Each)
open import CA18B.Hints hiding (at)
open import CA18B.Numbers
open import CA18B.Syntax using (Sum; at; _⊕_)
open import CA19F.Package using (Route; hints-for; route)
open import CA19F.Program
open import CA20F.Support
open import CA25A.Controls using (ways; given; x₀; y₀)
open import CA25A.Queries
open import CA27A.Steps

-- The key after `i` in `mostly`
next : ID → ID
next i = false ∷ true ∷ i

skips : Nat → ID → ID
skips zero    i = i
skips (suc a) i = skips a (next i)

-- `n` keys from `i` on, and the bits that lead to 0
from : ID → Nat → List ID
from i zero    = []
from i (suc n) = i ∷ from (next i) n

ones : ID → Nat → List (ID × Bool)
ones i zero    = []
ones i (suc n) = (i , true) ∷ ones (next i) n

------------------------------------------------------------------------
-- 1. The number `x`

X : ID → Nat → Natᴸ
X i n = mostlyᴸ i (numᴸ n) (numᴸ 2)

Y : Natᴸ
Y = nil-orᴸ y₀ (numᴸ 2)

no-keys : (n : Nat) → keysᴺ (numᴸ n) ≡ []
no-keys zero    = refl
no-keys (suc n) = no-keys n

keys-X : (i : ID) (n : Nat) → keysᴺ (X i n) ≡ from i n
keys-X i zero    = refl
keys-X i (suc n) = cong (i ∷_) (keys-X (next i) n)

range-X : (i : ID) (n : Nat) → range (X i (suc n)) ≡ just (0 , 2)
range-X i zero    = refl
range-X i (suc n) = cong (either (just (2 , 2))) (range-X (next i) n)

-- Where 2 is too much, every choice has to go the other way.
needed-X : (ok : Nat → Bool) → ok 2 ≡ false → ok 0 ≡ true → (i : ID) (n : Nat) → needed ok (X i n) ≡ just (ones i n)
needed-X ok p q i zero    = cong when-true q
needed-X ok p q i (suc n) = two (cong when-true p) (needed-X ok p q (next i) n)
  where
  two : {b c : Bits} → b ≡ nothing → c ≡ just (ones (next i) n) → turn i b c ≡ just ((i , true) ∷ ones (next i) n)
  two refl refl = refl

no-way-X : (ok : Nat → Bool) → ok 2 ≡ false → ok 0 ≡ false → (i : ID) (n : Nat) → needed ok (X i n) ≡ nothing
no-way-X ok p q i zero    = cong when-true q
no-way-X ok p q i (suc n) = two (cong when-true p) (no-way-X ok p q (next i) n)
  where
  two : {b c : Bits} → b ≡ nothing → c ≡ nothing → turn i b c ≡ nothing
  two refl refl = refl

------------------------------------------------------------------------
-- 2. The keys are different: each is longer than the one before.

long : ID → Nat
long []      = zero
long (_ ∷ i) = suc (long i)

shorter-differs : (i j : ID) → suc (long j) ≤ long i → sameID i j ≡ false
shorter-differs (false ∷ i) []          _ = refl
shorter-differs (true ∷ i)  []          _ = refl
shorter-differs (false ∷ i) (false ∷ j) h = shorter-differs i j h
shorter-differs (true ∷ i)  (true ∷ j)  h = shorter-differs i j h
shorter-differs (false ∷ i) (true ∷ j)  _ = refl
shorter-differs (true ∷ i)  (false ∷ j) _ = refl

one-on : (m n : Nat) → m ≤ n → m ≤ suc n
one-on zero    n       h = tt
one-on (suc m) (suc n) h = one-on m n h

next-longer : (j i : ID) → suc (long j) ≤ long i → suc (long j) ≤ long (next i)
next-longer j i h = one-on (suc (long j)) (suc (long i)) (one-on (suc (long j)) (long i) h)

itself-shorter : (i : ID) → suc (long i) ≤ long (next i)
itself-shorter i = one-on (long i) (long i) (≤-refl (long i))

not-from : (j i : ID) (n : Nat) (ks : List ID) → suc (long j) ≤ long i → unknown-of ks j ≡ nothing → unknown-of (from i n ++ ks) j ≡ nothing
not-from j i zero    ks h e = e
not-from j i (suc n) ks h e = two (shorter-differs i j h) (not-from j (next i) n ks (next-longer j i h) e)
  where
  two : {b : Bool} {m : Maybe _} → b ≡ false → m ≡ nothing → among i (from (next i) n ++ ks) b m ≡ nothing
  two refl refl = refl

with-new : (i : ID) (ks : List ID) → unknown-of ks i ≡ nothing → with-key i ks ≡ i ∷ ks
with-new i ks e = cong (λ m → unless-there m i ks) e

-- Nothing is listed twice, if nothing in `ks` is a key of the number.
distinct-from : (i : ID) (n : Nat) (ks : List ID) → distinct ks ≡ ks
              → ((j : ID) → j ∈ from i n → unknown-of ks j ≡ nothing) → distinct (from i n ++ ks) ≡ from i n ++ ks
distinct-from i zero    ks e h = e
distinct-from i (suc n) ks e h = trans (cong (with-key i) (distinct-from (next i) n ks e λ j m → h j (inr m)))
  (with-new i (from (next i) n ++ ks) (not-from i (next i) n ks (itself-shorter i) (h i (inl refl))))


-- `y₀` is no key of `x`.
no-y : (n : Nat) → unknown-of (from x₀ n ++ []) y₀ ≡ nothing
no-y zero    = refl
no-y (suc n) = cong (among x₀ (from (next x₀) n ++ []) false) (not-from y₀ (next x₀) n [] tt refl)

y-differs : (i : ID) (n : Nat) → suc (long y₀) ≤ long i → (j : ID) → j ∈ from i n → sameID y₀ j ≡ false
y-differs i (suc n) h .i (inl refl) = shorter-differs′ y₀ i h
  where
  shorter-differs′ : (i j : ID) → suc (long i) ≤ long j → sameID i j ≡ false
  shorter-differs′ []          (_ ∷ j)     _ = refl
  shorter-differs′ (false ∷ i) (false ∷ j) h = shorter-differs′ i j h
  shorter-differs′ (true ∷ i)  (true ∷ j)  h = shorter-differs′ i j h
  shorter-differs′ (false ∷ i) (true ∷ j)  _ = refl
  shorter-differs′ (true ∷ i)  (false ∷ j) _ = refl
y-differs i (suc n) h j (inr m) = y-differs (next i) n (next-longer y₀ i h) j m

x-not-y : (n : Nat) (j : ID) → j ∈ from x₀ n → sameID y₀ j ≡ false
x-not-y (suc n) .x₀ (inl refl) = refl
x-not-y (suc n) j   (inr m)    = y-differs (next x₀) n tt j m

------------------------------------------------------------------------
-- 3. The query when it comes to the test, and its two key lists

pays : Sum (ways ▸ nat ▸ nat)
pays = at here ⊕ (at here ⊕ at (there here))

query : Program ways
query = draw mostlyᴱ mostlyᴸ (εˢ ▹ˢ at (there here) ▹ˢ at here)
  (draw nil-orᴱ nil-orᴸ (εˢ ▹ˢ at (there here)) (test pays (at (there here)) (at here)))

at-guard : Nat → Point
at-guard n = at-test query [] (given 1 n 2)

its-route : (n : Nat) → route late-offer [] (given 1 n 2) ≡ hints-for 1 (at-guard n)
its-route n = refl

all-keys sum-keys : Nat → List ID
all-keys n = from x₀ n ++ (y₀ ∷ [])
sum-keys n = y₀ ∷ (from x₀ n ++ [])

draws-list : (n : Nat) → keys-of (at-guard n) ≡ all-keys n
draws-list n = trans (cong distinct (trans (cong (λ ks → ((ks ++ []) ++ keysᴺ (X x₀ n)) ++ (y₀ ∷ [])) (no-keys n)) (cong (_++ (y₀ ∷ [])) (keys-X x₀ n))))
  (distinct-from x₀ n (y₀ ∷ []) refl λ j m → cong (λ b → among y₀ [] b nothing) (x-not-y n j m))

sum's-list : (n : Nat) → support (at-guard n) ≡ sum-keys n
sum's-list n = trans (cong (λ ks → distinct (y₀ ∷ (ks ++ []))) (keys-X x₀ n))
  (trans (cong (with-key y₀) (distinct-from x₀ n [] refl λ _ _ → refl)) (with-new y₀ (from x₀ n ++ []) (no-y n)))

------------------------------------------------------------------------
-- 4. The hints. `1 = y + y + x` leaves only 0 for each. After `y = 0` nothing is left.

-- The hint at each place of `y`
zeros : Nat → List (ID × Bool)
zeros n = (y₀ , false) ∷ (ones x₀ n ++ [])

module _ (n : Nat) where

  private
    γ = Point.numbers (at-guard (suc n))
    y x : Item (ways ▸ nat ▸ nat)
    y = Item.at here
    x = Item.at (there here)

    -- `needed` for `x`, where 2 is too much and 0 is right
    x-is-0 : (r : Range) → r ≡ just (0 , 4) ⊎ r ≡ just (0 , 2) → needed (fits r 1 1) (X x₀ (suc n)) ≡ just (ones x₀ (suc n))
    x-is-0 .(just (0 , 4)) (inl refl) = needed-X (fits (just (0 , 4)) 1 1) refl refl x₀ (suc n)
    x-is-0 .(just (0 , 2)) (inr refl) = needed-X (fits (just (0 , 2)) 1 1) refl refl x₀ (suc n)

    y-is-0 : (c : Nat) → c ≡ 1 ⊎ c ≡ 2 → (r : Range) → r ≡ just (0 , 2) → needed (fits (add-ranges r (just (0 , 0))) c 1) Y ≡ just ((y₀ , false) ∷ [])
    y-is-0 .1 (inl refl) .(just (0 , 2)) refl = refl
    y-is-0 .2 (inr refl) .(just (0 , 2)) refl = refl

    together : {b c : Bits} {bs cs : List (ID × Bool)} → b ≡ just bs → c ≡ just cs → all-of b (all-of c (just [])) ≡ just (bs ++ (cs ++ []))
    together refl refl = refl

  hint-one : bits γ (just 1) (y ∷ y ∷ x ∷ []) ≡ just (zeros (suc n))
  hint-one = together (y-is-0 2 (inr refl) (range (X x₀ (suc n))) (range-X x₀ n)) (x-is-0 _ (inl refl))

  hint-two : bits γ (just 1) (y ∷ x ∷ []) ≡ just (zeros (suc n))
  hint-two = together (y-is-0 1 (inl refl) (range (X x₀ (suc n))) (range-X x₀ n)) (x-is-0 _ (inr refl))

  hint-three : bits γ (just 1) (x ∷ []) ≡ nothing
  hint-three = cong (λ b → all-of b (just [])) (no-way-X (fits (just (0 , 0)) 1 1) refl refl x₀ (suc n))
