{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37D, first part: a question in a region's own names, and the same question in the names of the whole family. CA36D gives each region a ledger
-- of its own. What is worth a solve there is worth a solve in the whole ledger, and the other way round. So a region's certificate can name
-- questions that the whole client pays. That needs only that no member is in the region twice.

module CA37D.Own where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Agda.Builtin.Nat using (_<_)
open import CA13D.Arithmetic using (choose ; smaller)
open import CA13H.Language using (Var)
open import CA15C.Finite using (size)
open import CA29D.Forest using (Family ; at)
open import CA30E.Grow using (each ; same)
open import CA30E.Orders using (at-each)
open import CA30R.Ledger using (low ; high ; thirds ; Ledger ; look ; larger ; found-third ; squeezed ; certain)
open import CA30R.Spend using (Question ; pair ; triple ; open-question)
open import CA31E.Resume using (is-third ; _or_ ; _and-not_ ; answered ; unasked)
open import CA33F.Tail using (Known ; known ; ledger ; beyond ; asked ; Asked ; plain ; wanted ; question ; still-wanted ; worth)
open import CA36D.Regions using (as-family ; one-further ; place-in ; renamed ; inside ; cut ; part)
open import CA36D.Split using (one-if ; times)

private variable
  A : Set
  m n : Nat

------------------------------------------------------------------------
-- 1. The names of the whole family

back : Family (Var n) m → Question m → Question n
back ps (pair i j)     = pair (at ps i) (at ps j)
back ps (triple i j k) = triple (at ps i) (at ps j) (at ps k)

-- Each place of the region is found again from its member. So no member has two places.
Distinct : Family (Var n) m → Set
Distinct {m = m} ps = (i : Var m) → place-in ps (at ps i) ≡ just i

private
  one-place : {i j : A} → just i ≡ just j → i ≡ j
  one-place {i = i} = cong (λ { nothing → i ; (just k) → k })

------------------------------------------------------------------------
-- 2. A region with no member twice

same-self : (a : Var n) → same a a ≡ true
same-self {suc n} (inl _) = refl
same-self {suc n} (inr a) = same-self a

private
  same-eq : (a b : Var n) → same a b ≡ true → a ≡ b
  same-eq {suc n} (inl _) (inl _) e = refl
  same-eq {suc n} (inl _) (inr _) ()
  same-eq {suc n} (inr _) (inl _) ()
  same-eq {suc n} (inr a) (inr b) e = cong inr (same-eq a b e)

  -- What has a place is counted.
  counted : (g : List (Var n)) (i : Var (size g)) → Σ Nat λ k → times (at (as-family g) i) g ≡ suc k
  counted (a ∷ g) (inl _) = times a g , cong (λ b → one-if b + times a g) (same-self a)
  counted (a ∷ g) (inr i) = by (one-if (same b a)) (counted g i)
    where
    b = at (as-family g) i
    by : (o : Nat) → Σ Nat (λ k → times b g ≡ suc k) → Σ Nat λ k → o + times b g ≡ suc k
    by zero    h       = h
    by (suc o) (k , _) = o + times b g , refl

  at-most-one : {o k : Nat} → o + suc k ≡ 1 → o ≡ 0
  at-most-one {zero}        _ = refl
  at-most-one {suc zero}    ()
  at-most-one {suc (suc o)} ()

  smaller-one : {o k : Nat} → (o + k ≡ 0) ⊎ (o + k ≡ 1) → (k ≡ 0) ⊎ (k ≡ 1)
  smaller-one {zero}        h        = h
  smaller-one {suc zero}    (inl ())
  smaller-one {suc zero}    (inr e)  = inl (cong (λ { zero → zero ; (suc k) → k }) e)
  smaller-one {suc (suc o)} (inl ())
  smaller-one {suc (suc o)} (inr ())

-- Each member at most once
Single : List (Var n) → Set
Single {n} g = (a : Var n) → (times a g ≡ 0) ⊎ (times a g ≡ 1)

distinct : (g : List (Var n)) → Single g → Distinct (as-family g)
distinct (a ∷ g) s (inl _) = cong (λ b → choose b (just (inl tt)) (one-further (place-in (as-family g) a))) (same-self a)
distinct (a ∷ g) s (inr i) = by (same b a) refl (s b) (counted g i)
  where
  b = at (as-family g) i
  by : (c : Bool) → same b a ≡ c → (one-if (same b a) + times b g ≡ 0) ⊎ (one-if (same b a) + times b g ≡ 1) → Σ Nat (λ k → times b g ≡ suc k) →
       choose c (just (inl tt)) (one-further (place-in (as-family g) b)) ≡ just (inr i)
  by false _ _       _       = cong one-further (distinct g (λ c → smaller-one {one-if (same c a)} (s c)) i)
  by true  e h (k , f) = ⊥-elim (none h)
    where
    two : one-if (same b a) + times b g ≡ suc (suc k)
    two = trans (cong (λ c → one-if c + times b g) e) (cong suc f)
    none : (one-if (same b a) + times b g ≡ 0) ⊎ (one-if (same b a) + times b g ≡ 1) → ⊥
    none (inl z) = never (trans (sym two) z)
      where
      never : {k : Nat} → suc k ≡ 0 → ⊥
      never ()
    none (inr o) = never (trans (sym two) o)
      where
      never : {k : Nat} → suc (suc k) ≡ 1 → ⊥
      never ()

------------------------------------------------------------------------
-- 3. The two ledgers say the same of a question.

module _ (t : Ledger n) (ps : Family (Var n) m) (D : Distinct ps) where

  private
    -- Two places are the same exactly if their members are.
    alike : (i j : Var m) → same i j ≡ same (at ps i) (at ps j)
    alike i j = by (same i j) (same (at ps i) (at ps j)) refl refl
      where
      by : (b c : Bool) → same i j ≡ b → same (at ps i) (at ps j) ≡ c → b ≡ c
      by true  true  _ _ = refl
      by false false _ _ = refl
      by true  false e f = trans (sym (trans (cong (λ j → same (at ps i) (at ps j)) (sym (same-eq i j e))) (same-self (at ps i)))) f
      by false true  e f = trans (sym e) (trans (cong (same i) (sym (one-place (trans (sym (D i)) (trans (cong (place-in ps) (same-eq (at ps i) (at ps j) f)) (D j)))))) (same-self i))

    looked : (i j : Var m) → look (part t ps) i j ≡ cut t ps (look t (at ps i) (at ps j))
    looked i j = trans (cong (λ row → at row j) (at-each (λ a → each (λ b → cut t ps (look t a b)) ps) ps i)) (at-each (λ b → cut t ps (look t (at ps i) b)) ps j)

    -- A name that has no place, or that of its member
    Its : Var n → Maybe (Var m) → Set
    Its a nothing  = (i : Var m) → same (at ps i) a ≡ false
    Its a (just j) = at ps j ≡ a

  placed : (a : Var n) → Its a (place-in ps a)
  placed a = by (place-in ps a) refl
    where
    by : (o : Maybe (Var m)) → place-in ps a ≡ o → Its a o
    by nothing  e i = no (same (at ps i) a) refl
      where
      no : (b : Bool) → same (at ps i) a ≡ b → b ≡ false
      no false _ = refl
      no true  f = ⊥-elim (never (trans (sym (D i)) (trans (cong (place-in ps) (same-eq (at ps i) a f)) e)))
        where
        never : {i : Var m} → just i ≡ nothing → ⊥
        never ()
    by (just j) e = has ps a j e
      where
      has : {k : Nat} (qs : Family (Var n) k) (a : Var n) (j : Var k) → place-in qs a ≡ just j → at qs j ≡ a
      has {suc k} (qs , q) a j = on (same a q) refl (place-in qs a) (has qs a) j
        where
        on : (b : Bool) → same a q ≡ b → (o : Maybe (Var k)) → ((j : Var k) → o ≡ just j → at qs j ≡ a) → (j : Var (suc k)) → choose b (just (inl tt)) (one-further o) ≡ just j → at (qs , q) j ≡ a
        on true  e _        h j f = subst (λ j → at (qs , q) j ≡ a) (one-place f) (sym (same-eq a q e))
        on false e nothing  h j ()
        on false e (just i) h j f = subst (λ j → at (qs , q) j ≡ a) (one-place f) (h i refl)

  private
    is-inside : (i : Var m) (ts : List (Var n × Nat)) → is-third i (inside t ps ts) ≡ is-third (at ps i) ts
    is-inside i []             = refl
    is-inside i ((a , v) ∷ ts) = by (place-in ps a) (placed a)
      where
      by : (o : Maybe (Var m)) → Its a o → is-third i (renamed o v (inside t ps ts)) ≡ (same (at ps i) a or is-third (at ps i) ts)
      by nothing  h = trans (is-inside i ts) (sym (cong (_or is-third (at ps i) ts) (h i)))
      by (just j) h = trans (cong (_or is-third i (inside t ps ts)) (trans (alike i j) (cong (same (at ps i)) h))) (cong (same (at ps i) a or_) (is-inside i ts))

    found-inside : (i : Var m) (ts : List (Var n × Nat)) → found-third i (inside t ps ts) ≡ found-third (at ps i) ts
    found-inside i []             = refl
    found-inside i ((a , v) ∷ ts) = by (place-in ps a) (placed a)
      where
      by : (o : Maybe (Var m)) → Its a o → found-third i (renamed o v (inside t ps ts)) ≡ choose (same (at ps i) a) v (found-third (at ps i) ts)
      by nothing  h = trans (found-inside i ts) (sym (cong (λ b → choose b v (found-third (at ps i) ts)) (h i)))
      by (just j) h = trans (cong (λ b → choose b v (found-third i (inside t ps ts))) (trans (alike i j) (cong (same (at ps i)) h))) (cong (choose (same (at ps i) a) v) (found-inside i ts))

    low-same : (i j : Var m) → low (look (part t ps) i j) ≡ low (look t (at ps i) (at ps j))
    low-same i j = cong low (looked i j)

    high-same : (i j : Var m) → high (look (part t ps) i j) ≡ high (look t (at ps i) (at ps j))
    high-same i j = cong high (looked i j)

    both : {A B C : Set} (f : A → B → C) {a a′ : A} {b b′ : B} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
    both f refl refl = refl

    stored-same : (i j k : Var m) → is-third i (thirds (look (part t ps) j k)) ≡ is-third (at ps i) (thirds (look t (at ps j) (at ps k)))
    stored-same i j k = trans (cong (λ c → is-third i (thirds c)) (looked j k)) (is-inside i (thirds (look t (at ps j) (at ps k))))

    found-same : (i j k : Var m) → found-third i (thirds (look (part t ps) j k)) ≡ found-third (at ps i) (thirds (look t (at ps j) (at ps k)))
    found-same i j k = trans (cong (λ c → found-third i (thirds c)) (looked j k)) (found-inside i (thirds (look t (at ps j) (at ps k))))

  answered-same : (q : Question m) → answered (part t ps) q ≡ answered t (back ps q)
  answered-same (pair i j)     = refl
  answered-same (triple i j k) = both _or_ (stored-same i j k) (both _or_ (stored-same i k j) (both _or_ (stored-same j i k) (both _or_ (stored-same j k i) (both _or_ (stored-same k i j) (stored-same k j i)))))

  module _ (ns : Family Nat n) where
    private
      own = each (at ns) ps

      squeezed-same : (i j k : Var m) → squeezed own (part t ps) i j k ≡ squeezed ns t (at ps i) (at ps j) (at ps k)
      squeezed-same i j k = both _-_ (both _+_ (low-same i j) (low-same j k)) (at-each (at ns) ps j)
        where open import Agda.Builtin.Nat using (_-_)

      certain-same : (i j k : Var m) → certain own (part t ps) i j k ≡ certain ns t (at ps i) (at ps j) (at ps k)
      certain-same i j k = both larger (found-same i j k) (both larger (squeezed-same i j k) (both larger (squeezed-same j i k) (squeezed-same i k j)))

    open-same : (q : Question m) → open-question own (part t ps) q ≡ open-question ns t (back ps q)
    open-same (pair i j)     = both _<_ (low-same i j) (high-same i j)
    open-same (triple i j k) = both _<_ (certain-same i j k) (both smaller (high-same i j) (both smaller (high-same j k) (high-same i k)))

    unasked-same : (q : Question m) → unasked own (part t ps) q ≡ unasked ns t (back ps q)
    unasked-same q = both _and-not_ (open-same q) (answered-same q)

------------------------------------------------------------------------
-- 4. The same for CA33F's questions. The numbers beside the ledger belong to the whole client, so the region has them as they are.

part-of : Known n → Family (Var n) m → Known m
part-of t ps = known (part (ledger t) ps) (beyond t) (asked t)

back-asked : Family (Var n) m → Asked m → Asked n
back-asked ps (plain q)          = plain (back ps q)
back-asked ps (wanted r s a b c) = wanted r s (at ps a) (at ps b) (at ps c)

-- The member that a payment is booked to
payer : Asked m → Var m
payer q = by (question q)
  where
  by : Question _ → Var _
  by (pair a _)     = a
  by (triple a _ _) = a

worth-same : (ns : Family Nat n) (t : Known n) (ps : Family (Var n) m) → Distinct ps → (q : Asked m) → worth (each (at ns) ps) (part-of t ps) q ≡ worth ns t (back-asked ps q)
worth-same ns t ps D (plain q)          = unasked-same (ledger t) ps D ns q
worth-same ns t ps D (wanted r _ a b c) = cong (λ b → choose (still-wanted (beyond t) (asked t) r) (choose b false true) false) (answered-same (ledger t) ps D (triple a b c))
