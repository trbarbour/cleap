{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34R, the theorems for CA27F's blocks, with CA34F's six products for a positive number and CA34E's
-- twelve inequalities for 0.
--
-- * `sound`: the number that all four share passes every test.
-- * `ends`: CA33E's interval is one number, or it goes from 0 to the smallest triple, and then both ends
--   pass every test (`left-over`).
-- * `same-question`: so what the tests leave is one number only if the interval is one. A client that uses
--   them asks for all four in exactly the same cases, and saves no solve.
module CA34R.Right where

open import Kics.Base
open import Kics.Bag using (subst ; sym ; trans ; cong)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; smaller ; test-true)
open import CA13H.Language using (Val)
open import CA15C.Finite using (val-discrete)
open import CA27F.Exact using (Shows ; joint-exact ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family ; at)
open import CA30R.Ledger using (from-to ; lowest ; highest)
open import CA31E.Resume using (meets)
open import CA32P.Escape using (p₁ ; p₂ ; p₃ ; p₄)
open import CA33E.Interval
open import CA34E.Closed using (third ; block-closed)
open import CA34E.Right using (numbers-of ; third-laws)
open import CA34F.Filter using (allows ; candidates)
open import CA34F.Right using (module OfBlocks ; candidate)
open import CA34F.Third using (sum ; Closed)
open import CA34R.Ends using (module Ends)
open import CA34R.Zero

private
  -- The two studies write the same sum in two ways.
  same-bit : (a b c : Bool) → snd (third 1 (tt , a) (tt , b) (tt , c)) ≡ snd (sum 1 (tt , a) (tt , b) (tt , c))
  same-bit true  true  true  = refl
  same-bit true  true  false = refl
  same-bit true  false true  = refl
  same-bit true  false false = refl
  same-bit false true  true  = refl
  same-bit false true  false = refl
  same-bit false false true  = refl
  same-bit false false false = refl

  same-sum : (j : Nat) (u v w : Val j) → third j u v w ≡ sum j u v w
  same-sum zero    _       _       _       = refl
  same-sum (suc j) (u , a) (v , b) (w , c) = pair (same-sum j u v w) (same-bit a b c)
    where
    pair : {v v′ : Val j} {b b′ : Bool} → v ≡ v′ → b ≡ b′ → _≡_ {A = Val (suc j)} (v , b) (v′ , b′)
    pair refl refl = refl

-- CA34F's hypothesis, from CA34E
blocks-closed : {j : Nat} (a : Block j) → Closed j (Shows a)
blocks-closed {j} a u v w p q r = subst (Shows a) (same-sum j u v w) (block-closed a u v w p q r)

------------------------------------------------------------------------
-- What the numbers give, for any fourteen of them

least : Proper → Nat
least n = smaller wxy (smaller wxz (smaller wyz xyz))
  where open Proper n

private
  least-allowed : (n : Proper) → let open Proper n in ((allows n wxy ≡ true) × (allows n wxz ≡ true)) × ((allows n wyz ≡ true) × (allows n xyz ≡ true)) → allows n (least n) ≡ true
  least-allowed n ((h₁ , h₂) , (h₃ , h₄)) = has wxy (smaller wxz (smaller wyz xyz)) h₁ (has wxz (smaller wyz xyz) h₂ (has wyz xyz h₃ h₄))
    where
    open Proper n
    has : (k l : Nat) → allows n k ≡ true → allows n l ≡ true → allows n (smaller k l) ≡ true
    has k l p r = one-of (k ≤ᵇ l)
      where
      one-of : (d : Bool) → allows n (choose d k l) ≡ true
      one-of true  = p
      one-of false = r

  -- A candidate stays, unless it is 0 and ruled out.
  stays : (n : Proper) (q : Nat) → q ∈ candidates n → (q ≡ 0 → zero-open? n ≡ true) → q ∈ left-over n
  stays n q m h = either (zero-open? n) h
    where
    not-zero : (qs : List Nat) → q ∈ qs → (q ≡ 0 → ⊥) → q ∈ without-zero qs
    not-zero (zero ∷ _)  (inl e) k = ⊥-elim (k (sym e))
    not-zero (zero ∷ _)  (inr i) _ = i
    not-zero (suc _ ∷ _) i       _ = i
    absurd : false ≡ true → ⊥
    absurd ()
    either : (d : Bool) → (q ≡ 0 → d ≡ true) → q ∈ choose d (candidates n) (without-zero (candidates n))
    either true  _ = m
    either false k = not-zero (candidates n) m (λ e → absurd (k e))

  both-stay : (n : Proper) (m : Nat) → four-limits n ≡ from-to 0 m → zero-open? n ≡ true → allows n m ≡ true → (0 ∈ left-over n) × (m ∈ left-over n)
  both-stay n m is pass allowed = stays n 0 (candidate n 0 (low 0) tt refl) (λ _ → pass) , stays n m (candidate n m (low m) (subst (λ k → m ≤ highest k) (sym is) (≤-refl m)) allowed) (λ _ → pass)
    where
    low : (q : Nat) → lowest (four-limits n) ≤ q
    low q = subst (λ k → lowest k ≤ q) (sym is) tt

  -- With both ends in it, more than one number is left.
  Ends-of : Proper → Nat → Set
  Ends-of n q = (four-limits n ≡ from-to q q) ⊎ ((four-limits n ≡ from-to 0 (least n)) × ((1 ≤ least n) × ((0 ∈ left-over n) × (least n ∈ left-over n))))

  one-left : (n : Proper) (q : Nat) → Ends-of n q → q ∈ left-over n → (r : Nat) → left-over n ≡ r ∷ [] → (four-limits n ≡ from-to q q) × (r ≡ q)
  one-left n q h m r is = by h
    where
    single : {k : Nat} → k ∈ (r ∷ []) → r ≡ k
    single (inl e) = e
    only : (k : Nat) → k ∈ left-over n → r ≡ k
    only k i = single (subst (k ∈_) is i)
    by : Ends-of n q → (four-limits n ≡ from-to q q) × (r ≡ q)
    by (inl h) = h , only q m
    by (inr (_ , some , z , t)) = ⊥-elim (subst (1 ≤_) (trans (sym (only (least n) t)) (only 0 z)) some)

  goes-on : (n : Proper) (q : Nat) → Ends-of n q → meets (four-limits n) ≡ false → (0 ∈ left-over n) × ((least n ∈ left-over n) × (1 ≤ least n))
  goes-on n q (inr (_ , some , z , t)) _ = z , t , some
  goes-on n q (inl h) u = ⊥-elim (absurd (trans (sym (test-true q q (≤-refl q))) (trans (cong meets (sym h)) u)))
    where
    absurd : true ≡ false → ⊥
    absurd ()

------------------------------------------------------------------------
-- The blocks

module AllBlocks {j : Nat} = Ends (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right (third j) (third-laws j) block-closed

module _ {j : Nat} (as : Family (Block j) 4) where

  private
    a = at as p₁
    b = at as p₂
    c = at as p₃
    e = at as p₄
    n = numbers-of as
    q = tuples (joint (joint (joint a b) c) e)

  -- The number of all four is never ruled out.
  sound : q ∈ left-over n
  sound = stays n q (OfBlocks.four-kept a b c e (blocks-closed a) (blocks-closed b) (blocks-closed c) (blocks-closed e)) (AllBlocks.zero-right a b c e)

  -- One number, or from 0 to the smallest triple with both ends still there after all tests
  ends : (four-limits n ≡ from-to q q) ⊎ ((four-limits n ≡ from-to 0 (least n)) × ((1 ≤ least n) × ((0 ∈ left-over n) × (least n ∈ left-over n))))
  ends = by (AllBlocks.known-or-open a b c e)
    where
    by : AllBlocks.Known a b c e ⊎ AllBlocks.Open a b c e → Ends-of n q
    by (inl h) = inl h
    by (inr (is , some , pass)) = inr (is , some , both-stay n (least n) is pass (least-allowed n (OfBlocks.triples-allowed a b c e (blocks-closed a) (blocks-closed b) (blocks-closed c) (blocks-closed e))))

  -- If the tests leave one number, the interval was this number already, and all four share it.
  same-question : (r : Nat) → left-over n ≡ r ∷ [] → (four-limits n ≡ from-to q q) × (r ≡ q)
  same-question = one-left n q ends sound

  -- If the interval isn't one number, two different ones are left after the tests. So the question is still asked.
  still-asked : meets (four-limits n) ≡ false → (0 ∈ left-over n) × ((least n ∈ left-over n) × (1 ≤ least n))
  still-asked = goes-on n q ends
