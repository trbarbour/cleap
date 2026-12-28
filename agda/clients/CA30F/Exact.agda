{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30F, the theorems: all seven numbers are CA28P's, for any three blocks.
module CA30F.Exact where

open import Kics.Base
open import Agda.Builtin.Nat using (_==_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import CA13D.Arithmetic using (reflexive)
open import CA13H.Language using (Val ; _⇔_)
open import CA15C.Finite using (size ; val-discrete)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA28P.Exact using (triple-exact ; Any ; any-right)
open import CA28P.Lists using (as-long)
open import CA28P.Three
open import CA29D.Exact using (nothing-missing)
open import CA29E.Exact using (first-empty ; second-empty ; no-triple₁₂ ; no-triple₁₃ ; no-triple₂₃)
open import CA30F.Plan

private variable
  j : Nat

------------------------------------------------------------------------
-- 1. Containment

Within : Block j → Block j → Set
Within {j} a b = (v : Val j) → Shows a v → Shows b v

private
  counted : (a : Block j) → size (shown a) ≡ tuples a
  counted a = tuples-right a (shown a) (shown-lists a)

same-shown : (a b : Block j) → Within a b → Within b a → tuples a ≡ tuples b
same-shown {j} a b f g = trans (sym (counted a)) (trans (as-long (val-discrete j) (shown a) (shown b) (shown-lists a) (shown-lists b) λ v → f v , g v) (counted b))

module _ (a b : Block j) where

  -- A pair with as many tuples as its first block: that block lies in the second.
  first-within : tuples (joint a b) ≡ tuples a → Within a b
  first-within e v s = snd (fst (joint-exact a b v) (fst (snd (shown-lists (joint a b)) v)
    (nothing-missing (val-discrete j) (shown (joint a b)) (shown a) (fst (shown-lists (joint a b)))
      (λ w m → snd (snd (shown-lists a) w) (fst (fst (joint-exact a b w) (fst (snd (shown-lists (joint a b)) w) m))))
      (reflexive (trans (counted a) (trans (sym e) (sym (counted (joint a b)))))) v (snd (snd (shown-lists a) v) s))))

  second-within : tuples (joint a b) ≡ tuples b → Within b a
  second-within e v s = fst (fst (joint-exact a b v) (fst (snd (shown-lists (joint a b)) v)
    (nothing-missing (val-discrete j) (shown (joint a b)) (shown b) (fst (shown-lists (joint a b)))
      (λ w m → snd (snd (shown-lists b) w) (snd (fst (joint-exact a b w) (fst (snd (shown-lists (joint a b)) w) m))))
      (reflexive (trans (counted b) (trans (sym e) (sym (counted (joint a b)))))) v (snd (snd (shown-lists b) v) s))))

  -- And back
  within-first : Within a b → tuples (joint a b) ≡ tuples a
  within-first f = same-shown (joint a b) a (λ v s → fst (fst (joint-exact a b v) s)) λ v s → snd (joint-exact a b v) (s , f v s)

  within-second : Within b a → tuples (joint a b) ≡ tuples b
  within-second f = same-shown (joint a b) b (λ v s → snd (fst (joint-exact a b v) s)) λ v s → snd (joint-exact a b v) (f v s , s)

  pair-first : {v : Val j} → Shows (joint a b) v → Shows a v
  pair-first {v} s = fst (fst (joint-exact a b v) s)

  pair-second : {v : Val j} → Shows (joint a b) v → Shows b v
  pair-second {v} s = snd (fst (joint-exact a b v) s)

  both : {v : Val j} → Shows a v → Shows b v → Shows (joint a b) v
  both {v} p q = snd (joint-exact a b v) (p , q)

------------------------------------------------------------------------
-- 2. The triple is the pair that is left, in all six directions.

module _ (a b c : Block j) where

  private
    parts : (v : Val j) → Shows (triple a b c) v → Shows a v × (Shows b v × Shows c v)
    parts v s = let (p , q) , r = fst (triple-exact a b c v) s in p , q , r

    whole : (v : Val j) → Shows a v → Shows b v → Shows c v → Shows (triple a b c) v
    whole v p q r = snd (triple-exact a b c v) ((p , q) , r)

    is₁₂ : ((v : Val j) → Shows a v → Shows b v → Shows c v) → tuples (triple a b c) ≡ tuples (joint a b)
    is₁₂ f = same-shown (triple a b c) (joint a b) (λ v s → let p , q , r = parts v s in both a b p q) λ v s → whole v (pair-first a b s) (pair-second a b s) (f v (pair-first a b s) (pair-second a b s))

    is₁₃ : ((v : Val j) → Shows a v → Shows c v → Shows b v) → tuples (triple a b c) ≡ tuples (joint a c)
    is₁₃ f = same-shown (triple a b c) (joint a c) (λ v s → let p , q , r = parts v s in both a c p r) λ v s → whole v (pair-first a c s) (f v (pair-first a c s) (pair-second a c s)) (pair-second a c s)

    is₂₃ : ((v : Val j) → Shows b v → Shows c v → Shows a v) → tuples (triple a b c) ≡ tuples (joint b c)
    is₂₃ f = same-shown (triple a b c) (joint b c) (λ v s → let p , q , r = parts v s in both b c q r) λ v s → whole v (f v (pair-first b c s) (pair-second b c s)) (pair-first b c s) (pair-second b c s)

  first-in-second : tuples (joint a b) ≡ tuples a → tuples (triple a b c) ≡ tuples (joint a c)
  first-in-second e = is₁₃ λ v p _ → first-within a b e v p

  second-in-first : tuples (joint a b) ≡ tuples b → tuples (triple a b c) ≡ tuples (joint b c)
  second-in-first e = is₂₃ λ v q _ → second-within a b e v q

  first-in-third : tuples (joint a c) ≡ tuples a → tuples (triple a b c) ≡ tuples (joint a b)
  first-in-third e = is₁₂ λ v p _ → first-within a c e v p

  third-in-first : tuples (joint a c) ≡ tuples c → tuples (triple a b c) ≡ tuples (joint b c)
  third-in-first e = is₂₃ λ v _ r → second-within a c e v r

  second-in-third : tuples (joint b c) ≡ tuples b → tuples (triple a b c) ≡ tuples (joint a b)
  second-in-third e = is₁₂ λ v _ q → first-within b c e v q

  third-in-second : tuples (joint b c) ≡ tuples c → tuples (triple a b c) ≡ tuples (joint a c)
  third-in-second e = is₁₃ λ v _ r → second-within b c e v r

  ----------------------------------------------------------------------
  -- 3. The last pair, through the first block

  first-is-second : tuples (joint a b) ≡ tuples a → tuples (joint a b) ≡ tuples b → tuples (joint b c) ≡ tuples (joint a c)
  first-is-second e f = same-shown (joint b c) (joint a c) (λ v s → both a c (second-within a b f v (pair-first b c s)) (pair-second b c s)) λ v s → both b c (first-within a b e v (pair-first a c s)) (pair-second a c s)

  first-is-third : tuples (joint a c) ≡ tuples a → tuples (joint a c) ≡ tuples c → tuples (joint b c) ≡ tuples (joint a b)
  first-is-third e f = same-shown (joint b c) (joint a b) (λ v s → both a b (second-within a c f v (pair-second b c s)) (pair-first b c s)) λ v s → both b c (pair-second a b s) (first-within a c e v (pair-first a b s))

  second-through-first : tuples (joint a b) ≡ tuples b → tuples (joint a c) ≡ tuples a → tuples (joint b c) ≡ tuples b
  second-through-first e f = within-first b c λ v q → first-within a c f v (second-within a b e v q)

  third-through-first : tuples (joint a b) ≡ tuples a → tuples (joint a c) ≡ tuples c → tuples (joint b c) ≡ tuples c
  third-through-first e f = within-second b c λ v r → first-within a b e v (second-within a c f v r)

------------------------------------------------------------------------
-- 4. What is known is right.

private
  Right : Known → Nat → Set
  Right nothing  n = ⊤
  Right (just k) n = k ≡ n

  same-to : (m n : Nat) → (m == n) ≡ true → m ≡ n
  same-to zero    zero    h = refl
  same-to zero    (suc n) ()
  same-to (suc m) zero    ()
  same-to (suc m) (suc n) h = cong suc (same-to m n h)

  rule : (m n k : Nat) {r : Known} {t : Nat} → (m ≡ n → k ≡ t) → Right r t → Right (if-same m and n then k else r) t
  rule m n k h s with m == n | same-to m n
  ... | true  | e = h (e refl)
  ... | false | _ = s

  solved : (k : Known) (a : Block j) → Right k (tuples a) → or-solve k a ≡ tuples a
  solved (just n) a h = h
  solved nothing  a h = refl

pair-right : (a b : Block j) → Right (pair-known (tuples a) (tuples b)) (tuples (joint a b))
pair-right a b = rule (tuples a) 0 0 (λ e → sym (first-empty a b e)) (rule (tuples b) 0 0 (λ e → sym (second-empty a b e)) tt)

module _ (a b c : Block j) where

  last-right : Right (last-known (tuples a) (tuples b) (tuples c) (tuples (joint a b)) (tuples (joint a c))) (tuples (joint b c))
  last-right with tuples (joint a b) == tuples a | same-to (tuples (joint a b)) (tuples a) | tuples (joint a b) == tuples b | same-to (tuples (joint a b)) (tuples b)
                | tuples (joint a c) == tuples a | same-to (tuples (joint a c)) (tuples a) | tuples (joint a c) == tuples c | same-to (tuples (joint a c)) (tuples c)
  ... | true  | p | true  | q | _     | r | _     | s = sym (first-is-second a b c (p refl) (q refl))
  ... | true  | p | false | q | true  | r | true  | s = sym (first-is-third a b c (r refl) (s refl))
  ... | true  | p | false | q | true  | r | false | s = pair-right b c
  ... | true  | p | false | q | false | r | true  | s = sym (third-through-first a b c (p refl) (s refl))
  ... | true  | p | false | q | false | r | false | s = pair-right b c
  ... | false | p | true  | q | true  | r | true  | s = sym (first-is-third a b c (r refl) (s refl))
  ... | false | p | true  | q | true  | r | false | s = sym (second-through-first a b c (q refl) (r refl))
  ... | false | p | true  | q | false | r | true  | s = pair-right b c
  ... | false | p | true  | q | false | r | false | s = pair-right b c
  ... | false | p | false | q | true  | r | true  | s = sym (first-is-third a b c (r refl) (s refl))
  ... | false | p | false | q | true  | r | false | s = pair-right b c
  ... | false | p | false | q | false | r | true  | s = pair-right b c
  ... | false | p | false | q | false | r | false | s = pair-right b c

  triple-right : Right (triple-known (tuples a) (tuples b) (tuples c) (tuples (joint a b)) (tuples (joint a c)) (tuples (joint b c))) (tuples (triple a b c))
  triple-right =
    rule n₁₂ 0 0 (λ e → sym (no-triple₁₂ a b c e)) (rule n₁₃ 0 0 (λ e → sym (no-triple₁₃ a b c e)) (rule n₂₃ 0 0 (λ e → sym (no-triple₂₃ a b c e))
    (rule n₁₂ (tuples a) n₁₃ (λ e → sym (first-in-second a b c e)) (rule n₁₂ (tuples b) n₂₃ (λ e → sym (second-in-first a b c e))
    (rule n₁₃ (tuples a) n₁₂ (λ e → sym (first-in-third a b c e)) (rule n₁₃ (tuples c) n₂₃ (λ e → sym (third-in-first a b c e))
    (rule n₂₃ (tuples b) n₁₂ (λ e → sym (second-in-third a b c e)) (rule n₂₃ (tuples c) n₁₃ (λ e → sym (third-in-second a b c e)) tt))))))))
    where
    n₁₂ = tuples (joint a b)
    n₁₃ = tuples (joint a c)
    n₂₃ = tuples (joint b c)

  ----------------------------------------------------------------------
  -- 5. All seven, and the union

  nested-is : nested a b c ≡ numbers-of a b c
  nested-is = steps (solved _ (joint a b) (pair-right a b)) (solved _ (joint a c) (pair-right a c))
    where
    n₁ = tuples a
    n₂ = tuples b
    n₃ = tuples c
    n₁₂ = tuples (joint a b)
    n₁₃ = tuples (joint a c)
    n₂₃ = tuples (joint b c)
    steps : {p q : Nat} → p ≡ n₁₂ → q ≡ n₁₃ → from-first n₁ n₂ n₃ p q a b c ≡ numbers-of a b c
    steps e f = trans (cong (λ p → from-first n₁ n₂ n₃ p _ a b c) e) (trans (cong (λ q → from-first n₁ n₂ n₃ n₁₂ q a b c) f)
      (trans (cong (λ r → from-pairs n₁ n₂ n₃ n₁₂ n₁₃ r a b c) (solved _ (joint b c) last-right)) (cong (numbers n₁ n₂ n₃ n₁₂ n₁₃ n₂₃) (solved _ (triple a b c) triple-right))))

  in-any-is : in-any-nested a b c ≡ in-any a b c
  in-any-is = cong any-of nested-is

  -- So it is the length of every list of the union without repeats.
  nested-right : (us : List (Val j)) → Lists (Any a b c) us → size us ≡ in-any-nested a b c
  nested-right us U = trans (any-right a b c us U) (sym in-any-is)

  triple-by-pairs-is : triple-by-pairs a b c ≡ tuples (triple a b c)
  triple-by-pairs-is with tuples (joint a b) == 0 | same-to (tuples (joint a b)) 0 | tuples (joint a b) == tuples a | same-to (tuples (joint a b)) (tuples a)
  ... | true  | e | _     | _ = sym (no-triple₁₂ a b c (e refl))
  ... | false | _ | true  | e = sym (first-in-second a b c (e refl))
  ... | false | _ | false | _ = refl
