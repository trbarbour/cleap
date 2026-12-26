{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22B, lists of numbers as text, with one spelling for each list. The text has the
-- digits 0 to 9 and one more symbol, which ends each number. So a text that was cut off
-- can't be read as a shorter number: its last end is missing, or a whole number is.
--
-- Reading alone is lenient: it takes 007, and drops digits that no end follows. What is
-- read is written again and compared with the text (CA22B.Header), and that leaves the one
-- spelling. So nothing about leading zeros has to be proved.
module CA22B.Text where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (_-_; _*_; quotient; quotient-fits; quotient-greatest; rest; never; +-zero; +-suc; +-comm; +-mono; more)
open import Agda.Builtin.Nat using (_==_)

data Symbol : Set where
  d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 : Symbol
  end : Symbol

code : Symbol → Nat
code d0 = 0
code d1 = 1
code d2 = 2
code d3 = 3
code d4 = 4
code d5 = 5
code d6 = 6
code d7 = 7
code d8 = 8
code d9 = 9
code end = 10

symbol : Nat → Symbol
symbol 0 = d0
symbol 1 = d1
symbol 2 = d2
symbol 3 = d3
symbol 4 = d4
symbol 5 = d5
symbol 6 = d6
symbol 7 = d7
symbol 8 = d8
symbol 9 = d9
symbol _ = end

------------------------------------------------------------------------
-- Writing

-- The digits of n, before what is there. The fuel is n + 1, and one is used for each digit.
digits : (fuel n : Nat) → List Symbol → List Symbol
digits-by : (fuel n q : Nat) → List Symbol → List Symbol
digits zero       n ds = ds
digits (suc fuel) n ds = digits-by fuel n (quotient n 9) ds
digits-by fuel n zero      ds = symbol n ∷ ds
digits-by fuel n q@(suc _) ds = digits fuel q (symbol (n - q * 10) ∷ ds)

write : List Nat → List Symbol
write []       = []
write (n ∷ ns) = digits (suc n) n (end ∷ write ns)

------------------------------------------------------------------------
-- Reading

read-from : Nat → List Symbol → List Nat
read-digit : Nat → Nat → List Symbol → List Nat
read-from n []         = []
read-from n (end ∷ cs) = n ∷ read-from 0 cs
read-from n (d0 ∷ cs)  = read-digit n 0 cs
read-from n (d1 ∷ cs)  = read-digit n 1 cs
read-from n (d2 ∷ cs)  = read-digit n 2 cs
read-from n (d3 ∷ cs)  = read-digit n 3 cs
read-from n (d4 ∷ cs)  = read-digit n 4 cs
read-from n (d5 ∷ cs)  = read-digit n 5 cs
read-from n (d6 ∷ cs)  = read-digit n 6 cs
read-from n (d7 ∷ cs)  = read-digit n 7 cs
read-from n (d8 ∷ cs)  = read-digit n 8 cs
read-from n (d9 ∷ cs)  = read-digit n 9 cs
read-digit n d cs = read-from (n * 10 + d) cs

read : List Symbol → List Nat
read = read-from 0

------------------------------------------------------------------------
-- What is written is read back

private
  symbol-read : (n r : Nat) (cs : List Symbol) → r ≤ 9 → read-from n (symbol r ∷ cs) ≡ read-from (n * 10 + r) cs
  symbol-read n 0 cs p = refl
  symbol-read n 1 cs p = refl
  symbol-read n 2 cs p = refl
  symbol-read n 3 cs p = refl
  symbol-read n 4 cs p = refl
  symbol-read n 5 cs p = refl
  symbol-read n 6 cs p = refl
  symbol-read n 7 cs p = refl
  symbol-read n 8 cs p = refl
  symbol-read n 9 cs p = refl

  minus-is : (a b : Nat) → (a + b) - a ≡ b
  minus-is zero    b = refl
  minus-is (suc a) b = minus-is a b

  small : (r : Nat) → (10 ≤ r → ⊥) → r ≤ 9
  small 0 h = tt
  small 1 h = tt
  small 2 h = tt
  small 3 h = tt
  small 4 h = tt
  small 5 h = tt
  small 6 h = tt
  small 7 h = tt
  small 8 h = tt
  small 9 h = tt
  small (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc r)))))))))) h = ⊥-elim (h tt)

  -- The last digit, and the number before it.
  divided : (n : Nat) → Σ Nat λ r → (quotient n 9 * 10 + r ≡ n) × (r ≤ 9)
  divided n = let r , e = rest (quotient n 9 * 10) n (quotient-fits n 9 (quotient n 9) (≤-refl (quotient n 9))) in
    r , (e , small r λ p → never (quotient n 9) (quotient-greatest n 9 (suc (quotient n 9))
      (subst (_≤ n) (+-comm (quotient n 9 * 10) 10) (subst (quotient n 9 * 10 + 10 ≤_) e (+-mono (quotient n 9 * 10) (quotient n 9 * 10) 10 r (≤-refl (quotient n 9 * 10)) p)))))

  shorter : (n q r : Nat) → suc q * 10 + r ≡ n → suc (suc q) ≤ n
  shorter n q r e = subst (suc (suc q) ≤_) e (+-mono 2 10 q (q * 10 + r) tt (≤-trans q (q * 10) (q * 10 + r) (tenfold q) (subst (q * 10 ≤_) (+-comm r (q * 10)) (more r (q * 10)))))
    where
    tenfold : (q : Nat) → q ≤ q * 10
    tenfold zero    = tt
    tenfold (suc q) = ≤-trans q (q * 10) (9 + q * 10) (tenfold q) (more 9 (q * 10))

  digits-read : (fuel n : Nat) (ds cs : List Symbol) → suc n ≤ fuel → read (digits fuel n ds ++ cs) ≡ read-from n (ds ++ cs)
  by-read     : (fuel n q r : Nat) (ds cs : List Symbol) → n ≤ fuel → q * 10 + r ≡ n → r ≤ 9 → read (digits-by fuel n q ds ++ cs) ≡ read-from n (ds ++ cs)
  digits-read (suc fuel) n ds cs p = let r , e , s = divided n in by-read fuel n (quotient n 9) r ds cs p e s
  by-read fuel n zero    r ds cs p e s = symbol-read 0 n (ds ++ cs) (subst (_≤ 9) e s)
  by-read fuel n (suc q) r ds cs p e s =
    trans (digits-read fuel (suc q) (symbol (n - suc q * 10) ∷ ds) cs (≤-trans (suc (suc q)) n fuel (shorter n q r e) p))
      (trans (cong (λ x → read-from (suc q) (symbol x ∷ (ds ++ cs))) (trans (cong (_- suc q * 10) (sym e)) (minus-is (suc q * 10) r)))
        (trans (symbol-read (suc q) r (ds ++ cs) s) (cong (λ m → read-from m (ds ++ cs)) e)))

-- Also with something after it.
written : (ns : List Nat) (cs : List Symbol) → read (write ns ++ cs) ≡ ns ++ read cs
written []       cs = refl
written (n ∷ ns) cs = trans (digits-read (suc n) n (end ∷ write ns) cs (≤-refl n)) (cong (n ∷_) (written ns cs))

++-nil : {A : Set} (xs : List A) → xs ++ [] ≡ xs
++-nil []       = refl
++-nil (x ∷ xs) = cong (x ∷_) (++-nil xs)

read-back : (ns : List Nat) → read (write ns) ≡ ns
read-back ns = trans (cong read (sym (++-nil (write ns)))) (trans (written ns []) (++-nil ns))

------------------------------------------------------------------------
-- Comparing texts and numbers

same-number : (a b : Nat) → (a == b) ≡ true → a ≡ b
same-number zero    zero    e = refl
same-number (suc a) (suc b) e = cong suc (same-number a b e)

itself : (a : Nat) → (a == a) ≡ true
itself zero    = refl
itself (suc a) = itself a

same : List Symbol → List Symbol → Bool
same []       []       = true
same []       (_ ∷ _)  = false
same (_ ∷ _)  []       = false
same (c ∷ cs) (d ∷ ds) = (code c == code d) && same cs ds

both-true : {a b : Bool} → (a && b) ≡ true → (a ≡ true) × (b ≡ true)
both-true {true} {true} e = refl , refl

private
  symbol-code : (s : Symbol) → symbol (code s) ≡ s
  symbol-code d0 = refl
  symbol-code d1 = refl
  symbol-code d2 = refl
  symbol-code d3 = refl
  symbol-code d4 = refl
  symbol-code d5 = refl
  symbol-code d6 = refl
  symbol-code d7 = refl
  symbol-code d8 = refl
  symbol-code d9 = refl
  symbol-code end = refl

  pair-up : {c d : Symbol} {cs ds : List Symbol} → c ≡ d → cs ≡ ds → c ∷ cs ≡ d ∷ ds
  pair-up refl refl = refl

same-text : (cs ds : List Symbol) → same cs ds ≡ true → cs ≡ ds
same-text []       []       e = refl
same-text (c ∷ cs) (d ∷ ds) e = let p , q = both-true e in
  pair-up (trans (sym (symbol-code c)) (trans (cong symbol (same-number (code c) (code d) p)) (symbol-code d))) (same-text cs ds q)

same-itself : (cs : List Symbol) → same cs cs ≡ true
same-itself []       = refl
same-itself (c ∷ cs) = trans (cong (_&& same cs cs) (itself (code c))) (same-itself cs)
