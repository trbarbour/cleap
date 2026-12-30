{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35B: which numbers a draw can still give after answers, by the depth of its questions.
-- Question k of a draw up to n is "is it n less k?". The draw gives its last number, 0, without a
-- question. So a list of answers leaves the depths `keeps f n`, and for one draw that can be any
-- set but the empty one (`one-draw`). Draws up to different numbers share their answers. If one
-- list of answers is right for a family of such draws, `propose` finds one that is (`proposed`).
module CA35B.Depths where

open import Agda.Builtin.Nat using (_-_)
open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime using (_≤_)

private
  absurd : {A : Set} → true ≡ false → A
  absurd ()

------------------------------------------------------------------------
-- 1. Tests over an initial part of the numbers

not : Bool → Bool
not true  = false
not false = true

_implies_ : Bool → Bool → Bool
true  implies b = b
false implies b = true

-- For all numbers up to m
every : Nat → (Nat → Bool) → Bool
every zero    p = p 0
every (suc m) p = p 0 && every m λ i → p (suc i)

and-left : (a b : Bool) → (a && b) ≡ true → a ≡ true
and-left true  b e = refl
and-left false b e = e

and-right : (a b : Bool) → (a && b) ≡ true → b ≡ true
and-right true  b e = e
and-right false b e = absurd (sym e)

both-true : {a b : Bool} → a ≡ true → b ≡ true → (a && b) ≡ true
both-true refl refl = refl

every-is : (m : Nat) (p : Nat → Bool) → every m p ≡ true → (i : Nat) → i ≤ m → p i ≡ true
every-is zero    p e zero    i≤ = e
every-is (suc m) p e zero    i≤ = and-left (p 0) _ e
every-is (suc m) p e (suc i) i≤ = every-is m (λ i → p (suc i)) (and-right (p 0) _ e) i i≤

is-every : (m : Nat) (p : Nat → Bool) → ((i : Nat) → i ≤ m → p i ≡ true) → every m p ≡ true
is-every zero    p h = h 0 tt
is-every (suc m) p h = both-true (h 0 tt) (is-every m _ λ i i≤ → h (suc i) i≤)

implied : (a b : Bool) → (a ≡ true → b ≡ true) → (a implies b) ≡ true
implied true  b h = h refl
implied false b h = refl

is-implied : (a b : Bool) → (a implies b) ≡ true → a ≡ true → b ≡ true
is-implied _ b e refl = e

not-true : (b : Bool) → not b ≡ true → b ≡ false
not-true false e = refl
not-true true  e = absurd (sym e)

is-false : {b : Bool} → b ≡ false → not b ≡ true
is-false refl = refl

never : {A : Set} {b : Bool} → b ≡ true → b ≡ false → A
never refl ()

------------------------------------------------------------------------
-- 2. What answers leave of one draw. `just false` is a yes, as for the runtime.

not-no not-yes : Maybe Bool → Bool
not-no (just true) = false
not-no _           = true
not-yes (just false) = false
not-yes _            = true

later : {A : Set} → (Nat → A) → Nat → A
later f k = f (suc k)

keeps : (Nat → Maybe Bool) → Nat → Nat → Bool
keeps f zero    k       = true
keeps f (suc n) zero    = not-no (f 0)
keeps f (suc n) (suc k) = not-yes (f 0) && keeps (later f) n k

-- Only the answers to its own questions matter.
keeps-same : (f g : Nat → Maybe Bool) (n k : Nat) → ((j : Nat) → suc j ≤ n → f j ≡ g j) → keeps f n k ≡ keeps g n k
keeps-same f g zero    k       h = refl
keeps-same f g (suc n) zero    h = cong not-no (h 0 tt)
keeps-same f g (suc n) (suc k) h = trans (cong (λ a → not-yes a && keeps (later f) n k) (h 0 tt))
  (cong (not-yes (g 0) &&_) (keeps-same (later f) (later g) n k λ j → h (suc j)))

-- A draw always gives something.
gives : (f : Nat → Maybe Bool) (n : Nat) → Σ Nat λ k → (k ≤ n) × (keeps f n k ≡ true)
gives f zero    = 0 , tt , refl
gives f (suc n) = by (f 0) refl
  where
  by : (a : Maybe Bool) → f 0 ≡ a → Σ Nat λ k → (k ≤ suc n) × (keeps f (suc n) k ≡ true)
  by nothing      e = 0 , tt , cong not-no e
  by (just false) e = 0 , tt , cong not-no e
  by (just true)  e = let k , k≤ , h = gives (later f) n in suc k , k≤ , both-true (cong not-yes e) h

-- And every other set of depths can be said.
one-draw : (P : Nat → Bool) (n k : Nat) → k ≤ n → P k ≡ true → Σ (Nat → Maybe Bool) λ f → (j : Nat) → j ≤ n → keeps f n j ≡ P j
one-draw P zero    zero k≤ e = (λ _ → nothing) , λ { zero _ → sym e }
one-draw P (suc n) k    k≤ e = by (every n λ j → not (P (suc j))) refl
  where
  first : Bool → (Nat → Maybe Bool) → Nat → Maybe Bool
  first b     f (suc j) = f j
  first true  f zero    = nothing
  first false f zero    = just true
  right : (b : Bool) → P 0 ≡ b → (f : Nat → Maybe Bool) → ((j : Nat) → j ≤ n → keeps f n j ≡ P (suc j)) → (j : Nat) → j ≤ suc n → keeps (first b f) (suc n) j ≡ P j
  right true  p f h zero    _  = sym p
  right false p f h zero    _  = sym p
  right true  p f h (suc j) j≤ = h j j≤
  right false p f h (suc j) j≤ = h j j≤
  at-last : (every n λ j → not (P (suc j))) ≡ true → (k : Nat) → k ≤ suc n → P k ≡ true → P 0 ≡ true
  at-last none zero    k≤ e = e
  at-last none (suc k) k≤ e = never e (not-true _ (every-is n _ none k k≤))
  some : (m : Nat) (Q : Nat → Bool) → (every m λ j → not (Q j)) ≡ false → Σ Nat λ k → (k ≤ m) × (Q k ≡ true)
  some zero    Q h = 0 , tt , flip (Q 0) h
    where
    flip : (b : Bool) → not b ≡ false → b ≡ true
    flip true  _ = refl
    flip false h = sym h
  some (suc m) Q h = or (Q 0) refl
    where
    or : (b : Bool) → Q 0 ≡ b → Σ Nat λ k → (k ≤ suc m) × (Q k ≡ true)
    or true  q = 0 , tt , q
    or false q = let k , k≤ , p = some m (later Q) (trans (sym (cong (λ b → not b && every m (λ j → not (Q (suc j)))) q)) h) in suc k , k≤ , p
  by : (b : Bool) → (every n λ j → not (P (suc j))) ≡ b → Σ (Nat → Maybe Bool) λ f → (j : Nat) → j ≤ suc n → keeps f (suc n) j ≡ P j
  by true  none = (λ _ → just false) , λ { zero _ → sym (at-last none k k≤ e) ; (suc j) j≤ → sym (not-true _ (every-is n _ none j j≤)) }
  by false h = let k , k≤ , p = some n (later P) h ; f , r = one-draw (later P) n k k≤ p in first (P 0) f , right (P 0) refl f r

------------------------------------------------------------------------
-- 3. Draws up to several numbers, all with the same answers. `R x` says that the draw up to x
-- matters, and `Q x k` that its depth k is wanted.

choose : (yes-fits no-fits : Bool) → Maybe Bool
choose true  _     = just false
choose false true  = just true
choose false false = nothing

module _ (m : Nat) (R : Nat → Bool) (Q : Nat → Nat → Bool) where

  -- The first question of the draws up to 1 .. m + 1. "Yes" fits if all want this depth and no later one.
  yes-fits no-fits : Bool
  yes-fits = every m λ x → R (suc x) implies (Q (suc x) 0 && every x λ k → not (Q (suc x) (suc k)))
  no-fits  = every m λ x → R (suc x) implies not (Q (suc x) 0)

propose : (m : Nat) (R : Nat → Bool) (Q : Nat → Nat → Bool) → Nat → Maybe Bool
propose zero    R Q j       = nothing
propose (suc m) R Q zero    = choose (yes-fits m R Q) (no-fits m R Q)
propose (suc m) R Q (suc j) = propose m (later R) (λ x k → Q (suc x) (suc k)) j

-- If some answers fit the whole family, then so do the proposed ones.
proposed : (m : Nat) (R : Nat → Bool) (Q : Nat → Nat → Bool) (d : Nat → Maybe Bool)
         → ((x : Nat) → x ≤ m → R x ≡ true → (k : Nat) → k ≤ x → keeps d x k ≡ Q x k)
         → (x : Nat) → x ≤ m → R x ≡ true → (k : Nat) → k ≤ x → keeps (propose m R Q) x k ≡ Q x k
proposed m       R Q d h zero    x≤ r zero k≤ = h 0 tt r 0 tt
proposed (suc m) R Q d h (suc x) x≤ r k    k≤ = by (d 0) refl k k≤
  where
  wants : (i : Nat) → i ≤ m → R (suc i) ≡ true → {a : Maybe Bool} → d 0 ≡ a → Q (suc i) 0 ≡ not-no a
  wants i i≤ r e = trans (sym (h (suc i) i≤ r 0 tt)) (cong not-no e)

  after : (i : Nat) → i ≤ m → R (suc i) ≡ true → {a : Maybe Bool} → d 0 ≡ a → (k : Nat) → k ≤ i → Q (suc i) (suc k) ≡ (not-yes a && keeps (later d) i k)
  after i i≤ r e k k≤ = trans (sym (h (suc i) i≤ r (suc k) k≤)) (cong (λ a → not-yes a && keeps (later d) i k) e)

  Answers-from : Maybe Bool → Set
  Answers-from a = (k : Nat) → k ≤ suc x → keeps (propose (suc m) R Q) (suc x) k ≡ Q (suc x) k

  -- The questions behind the first one, if it isn't answered by yes
  behind : {a : Maybe Bool} → d 0 ≡ a → not-yes a ≡ true → not-yes (propose (suc m) R Q 0) ≡ true → (k : Nat) → k ≤ x → keeps (propose (suc m) R Q) (suc x) (suc k) ≡ Q (suc x) (suc k)
  behind e n y k k≤ = trans (cong (_&& keeps (later (propose (suc m) R Q)) x k) y)
    (proposed m (later R) (λ x k → Q (suc x) (suc k)) (later d)
      (λ i i≤ r k k≤ → sym (trans (after i i≤ r e k k≤) (cong (_&& keeps (later d) i k) n))) x x≤ r k k≤)

  -- Both tests, seen from the draw up to x + 1
  says-yes : yes-fits m R Q ≡ true → (Q (suc x) 0 ≡ true) × ((k : Nat) → k ≤ x → Q (suc x) (suc k) ≡ false)
  says-yes e = let t = is-implied _ _ (every-is m _ e x x≤) r in and-left _ _ t , λ k k≤ → not-true _ (every-is x _ (and-right (Q (suc x) 0) _ t) k k≤)

  says-no : no-fits m R Q ≡ true → Q (suc x) 0 ≡ false
  says-no e = not-true _ (is-implied _ _ (every-is m _ e x x≤) r)

  chosen : (a b : Bool) (c : Maybe Bool) → (a ≡ true → c ≡ just false) → (a ≡ false → choose false b ≡ c) → choose a b ≡ c
  chosen true  b c h g = sym (h refl)
  chosen false b c h g = g refl

  by : (a : Maybe Bool) → d 0 ≡ a → Answers-from a
  by (just false) e = go
    where
    fits : yes-fits m R Q ≡ true
    fits = is-every m _ λ i i≤ → implied (R (suc i)) _ λ r → both-true (wants i i≤ r e) (is-every i _ λ k k≤ → is-false (after i i≤ r e k k≤))
    is-yes : propose (suc m) R Q 0 ≡ just false
    is-yes = cong (λ b → choose b (no-fits m R Q)) fits
    go : Answers-from (just false)
    go zero    _  = trans (cong not-no is-yes) (sym (wants x x≤ r e))
    go (suc k) k≤ = trans (cong (λ a → not-yes a && keeps (later (propose (suc m) R Q)) x k) is-yes) (sym (after x x≤ r e k k≤))
  by (just true) e = go
    where
    is-no : propose (suc m) R Q 0 ≡ just true
    is-no = chosen (yes-fits m R Q) (no-fits m R Q) (just true) (λ y → never (fst (says-yes y)) (wants x x≤ r e))
      λ _ → cong (choose false) (is-every m _ λ i i≤ → implied (R (suc i)) _ λ r → is-false (wants i i≤ r e))
    go : Answers-from (just true)
    go zero    _  = trans (cong not-no is-no) (sym (wants x x≤ r e))
    go (suc k) k≤ = behind e refl (cong not-yes is-no) k k≤
  by nothing e = go
    where
    is-open : propose (suc m) R Q 0 ≡ nothing
    is-open = chosen (yes-fits m R Q) (no-fits m R Q) nothing
      (λ y → let k , k≤ , q = gives (later d) x in never (trans (after x x≤ r e k k≤) q) (snd (says-yes y) k k≤))
      λ _ → neither (no-fits m R Q) λ n → never (wants x x≤ r e) (says-no n)
      where
      neither : (b : Bool) → (b ≡ true → nothing ≡ just true) → choose false b ≡ nothing
      neither true  h = sym (h refl)
      neither false h = refl
    go : Answers-from nothing
    go zero    _  = trans (cong not-no is-open) (sym (wants x x≤ r e))
    go (suc k) k≤ = behind e refl (cong not-yes is-open) k k≤
