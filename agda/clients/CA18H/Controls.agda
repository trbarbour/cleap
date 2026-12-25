{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18H, closed cases with expected answers written by hand. In sections 1 to 4 the
-- one parent is the empty row, and the solver has all of CA15C's laws.
module CA18H.Controls where

open import Kics.Base
open import Kics.Bag using (Dec; yes; no; Discrete; _≅_; iso; unique; trans; sym; cong)
open import CA13H.Language
open import CA15C.Signature
open import CA15C.Booleans
open import CA15C.Finite using (size; Once; inl≢inr; one-proof; val-discrete)
open import CA15C.Aged using (aged)
import CA15C.Table
open import CA18H.Lists
open import CA18H.Rows
import CA18H.Extension as E
import CA18H.Counting as C
import CA18H.Grown as Grown

true≢false : true ≡ false → ⊥
true≢false ()

------------------------------------------------------------------------
-- 1. An extra child. A bit picks two of three kids. The picks differ, and still the
-- product misses the third.

data Three : Set where
  a b c : Three

three-same : Discrete Three
three-same a a = yes refl
three-same b b = yes refl
three-same c c = yes refl
three-same a b = no λ ()
three-same a c = no λ ()
three-same b a = no λ ()
three-same b c = no λ ()
three-same c a = no λ ()
three-same c b = no λ ()

three-kids : Every Three
three-kids = record { list = a ∷ b ∷ c ∷ [] ; all = in-it ; once = λ k p q → trans (at k p) (sym (at k q)) }
  where
  in-it : (k : Three) → k ∈ (a ∷ b ∷ c ∷ [])
  in-it a = inl refl
  in-it b = inr (inl refl)
  in-it c = inr (inr (inl refl))
  at : (k : Three) (p : k ∈ (a ∷ b ∷ c ∷ [])) → p ≡ in-it k
  at a (inl p)             = cong inl (unique three-same p refl)
  at a (inr (inl ()))
  at a (inr (inr (inl ())))
  at a (inr (inr (inr ())))
  at b (inl ())
  at b (inr (inl p))       = cong (λ e → inr (inl e)) (unique three-same p refl)
  at b (inr (inr (inl ())))
  at b (inr (inr (inr ())))
  at c (inl ())
  at c (inr (inl ()))
  at c (inr (inr (inl p))) = cong (λ e → inr (inr (inl e))) (unique three-same p refl)
  at c (inr (inr (inr ())))

module Extra = Grown Three three-same three-kids Bool (λ { true → a ; false → b })

extra-apart : (x y : Bool) → Space.add Extra.space zero tt x ≡ Space.add Extra.space zero tt y → x ≡ y
extra-apart true  true  _ = refl
extra-apart false false _ = refl
extra-apart true  false e = ⊥-elim (a≢b (cong snd e))
  where a≢b : a ≡ b → ⊥
        a≢b ()
extra-apart false true  e = ⊥-elim (b≢a (cong snd e))
  where b≢a : b ≡ a → ⊥
        b≢a ()

extra-three : Counts Extra.space Extra.solver 1 (Extra.longer zero (Extra.every zero)) 3
extra-three = Extra.kid-count

-- There is one parent and there are two elements, and two is not the number.
extra-not-two : Counts Extra.space Extra.solver 1 (Extra.longer zero (Extra.every zero)) (1 * size (list both-bits)) → ⊥
extra-not-two n = 3≢2 (one-number Extra.space Extra.solver 1 (Extra.longer zero (Extra.every zero)) extra-three n)
  where 3≢2 : _≡_ {A = Nat} 3 2 → ⊥
        3≢2 ()

-- What fails is `rebuilt`: the third row is no extension of its restriction.
extra-not-free : E.Free Extra.space → ⊥
extra-not-free F = missed (newest zero (tt , c)) (cong snd (rebuilt zero (tt , c)))
  where
  open E.Read (E.free-read Extra.space F)
  missed : (x : Bool) → snd (Space.add Extra.space zero tt x) ≡ c → ⊥
  missed true  ()
  missed false ()

------------------------------------------------------------------------
-- 2. A collapsed extension: the row does not record the bit. One child, not two. What
-- fails is `newest-add`.

one-kid : Every ⊤
one-kid = record { list = tt ∷ [] ; all = λ _ → inl refl ; once = one-once (λ _ _ → yes refl) tt }

module Collapsed = Grown ⊤ (λ _ _ → yes refl) one-kid Bool (λ _ → tt)

collapsed-one : Counts Collapsed.space Collapsed.solver 1 (Collapsed.longer zero (Collapsed.every zero)) 1
collapsed-one = Collapsed.kid-count

collapsed-not-free : E.Free Collapsed.space → ⊥
collapsed-not-free F = true≢false (trans (sym (newest-add zero tt true)) (newest-add zero tt false))
  where open E.Read (E.free-read Collapsed.space F)

------------------------------------------------------------------------
-- 3. Both faults at once can cancel. Every bit is recorded as `true`, and a second child
-- is never reached. The product is right by accident, so a right number does not show
-- that the extension is free.

module Lucky = Grown Bool bit-same both-bits Bool (λ _ → true)

lucky-two : Counts Lucky.space Lucky.solver 1 (Lucky.longer zero (Lucky.every zero)) (1 * size (list both-bits))
lucky-two = Lucky.kid-count

lucky-not-free : E.Free Lucky.space → ⊥
lucky-not-free F = true≢false (trans (sym (newest-add zero tt true)) (newest-add zero tt false))
  where open E.Read (E.free-read Lucky.space F)

------------------------------------------------------------------------
-- 4. An unknown with no element is free, and its count is right: nothing. But hiding it
-- does not give the parent back. That needs an element, and not freeness.

no-kid : Every ⊥
no-kid = record { list = [] ; all = λ () ; once = λ () }

module Blank = Grown ⊥ (λ ()) no-kid ⊥ (λ k → k)

blank-free : E.Free Blank.space
blank-free = E.read-free Blank.space record { newest = λ n ω → snd ω ; newest-add = λ n ρ () ; rebuilt = λ { n (_ , ()) } }

blank-none : Counts Blank.space Blank.solver 1 (Blank.longer zero (Blank.every zero)) 0
blank-none = Blank.kid-count

blank-lost : (tt ∈ Blank.every zero) × (tt ∈ Blank.shorter zero (Blank.longer zero (Blank.every zero)) → ⊥)
blank-lost = inl refl , λ ()

-- With an element, hiding gives the parent back, free or not.
extra-back : (n : Nat) (xs : Extra.Rows n) (ρ : Extra.Row n) → (ρ ∈ Extra.shorter n (Extra.longer n xs)) ⇔ (ρ ∈ xs)
extra-back = fresh-hide Extra.space Extra.solver true
collapsed-back : (n : Nat) (xs : Collapsed.Rows n) (ρ : Collapsed.Row n) → (ρ ∈ Collapsed.shorter n (Collapsed.longer n xs)) ⇔ (ρ ∈ xs)
collapsed-back = fresh-hide Collapsed.space Collapsed.solver true

------------------------------------------------------------------------
-- 5. Bits. The parents are the two values of an older unknown `x`, and `y` is fresh.

parents : List (Val 1)
parents = (tt , false) ∷ (tt , true) ∷ []

parents-once : Once parents
parents-once ρ (inl p)       (inl q)       = cong inl (one-proof 1 p q)
parents-once ρ (inl p)       (inr (inl q)) = ⊥-elim (true≢false (cong snd (trans q (sym p))))
parents-once ρ (inr (inl p)) (inl q)       = ⊥-elim (true≢false (cong snd (trans p (sym q))))
parents-once ρ (inr (inl p)) (inr (inl q)) = cong (λ e → inr (inl e)) (one-proof 1 p q)
parents-once ρ (inl _)       (inr (inr ()))
parents-once ρ (inr (inl _)) (inr (inr ()))
parents-once ρ (inr (inr ())) _

in-parents : (ρ : Val 1) → ρ ∈ parents
in-parents (tt , false) = inl refl
in-parents (tt , true)  = inr (inl refl)

x y : Var 2
x = inr (inl tt)
y = inl tt

module Cases (D : Domain Atoms) where
  open Domain D
  open C Atoms D

  lists-parents : Lists Atoms D 1 (start 1) parents
  lists-parents ρ = (λ _ → start-in 1 ρ) , λ _ → in-parents ρ

  two : Counts Atoms D 1 (start 1) 2
  two = parents , lists-parents , parents-once , refl

  told : Atom 2 → Store 2
  told k = tell 2 (fresh 1 (start 1)) k

  counted : (k : Atom 2) → Counts Atoms D 2 (told k) (total (λ ρ → size (values (bits-free Atom Sat) both-bits val-discrete 1 (λ ω → sat? 2 ω k) ρ)) parents)
  counted k = told-count (bits-free Atom Sat) both-bits val-discrete 1 (start 1) k (λ ω → sat? 2 ω k) parents lists-parents parents-once

  free-four : Counts Atoms D 2 (fresh 1 (start 1)) 4
  free-four = doubles Atom Sat D 1 (start 1) two

  -- One bit forced: the same for both parents, or a different one for each.
  is-true-two : Counts Atoms D 2 (told (y is true)) 2
  is-true-two = counted (y is true)
  equal-two : Counts Atoms D 2 (told (y ≐ x)) 2
  equal-two = counted (y ≐ x)
  -- No bit allowed.
  none-zero : Counts Atoms D 2 (told (y ≢ y)) 0
  none-zero = counted (y ≢ y)
  -- Two for one parent and none for the other. The number is that of the parents, and
  -- yet one of them is gone.
  uneven-two : Counts Atoms D 2 (told (x is true)) 2
  uneven-two = counted (x is true)

  equal-kept : Counts Atoms D 1 (hide 1 (told (y ≐ x))) 2
  equal-kept = hide-count 1 (start 1) (told (y ≐ x)) _ (tell-extends 1 (start 1) (y ≐ x)) (λ ρ _ → (ρ , snd ρ) , refl , refl) two
  none-gone : Counts Atoms D 1 (hide 1 (told (y ≢ y))) 0
  none-gone = fst (hide-zero 1 (told (y ≢ y))) none-zero
  uneven-lost : In 1 (tt , false) (hide 1 (told (x is true))) → ⊥
  uneven-lost m = lost (snd (fst (hide-extends 1 (start 1) (told (x is true)) _ (tell-extends 1 (start 1) (x is true)) (tt , false)) m))
    where
    lost : Above Atoms 1 (λ ω → Sat 2 ω (x is true)) (tt , false) → ⊥
    lost (((tt , false) , _) , () , _)
    lost (((tt , true) , _) , _ , e) = true≢false (cong snd e)

module InStore = Cases aged
module InTable = Cases tabled

------------------------------------------------------------------------
-- 6. A sum that is no product: `x or y` allows one bit above `x` false and two above
-- `x` true. Hiding `y` gives both parents back.

wide : Domain WithOr
wide = CA15C.Table.table Wider WiderSat wider?

open Domain wide
open C WithOr wide

either : Wider 2
either = x or-is y

lists-wide : Lists WithOr wide 1 (start 1) parents
lists-wide ρ = (λ _ → start-in 1 ρ) , λ _ → in-parents ρ

either-values : (ρ : Val 1) → List Bool
either-values = values (bits-free Wider WiderSat) both-bits val-discrete 1 (λ ω → wider? 2 ω either)

either-each : (either-values (tt , false) ≡ true ∷ []) × (either-values (tt , true) ≡ true ∷ false ∷ [])
either-each = refl , refl

either-three : Counts WithOr wide 2 (tell 2 (fresh 1 (start 1)) either) 3
either-three = told-count (bits-free Wider WiderSat) both-bits val-discrete 1 (start 1) either (λ ω → wider? 2 ω either) parents lists-wide parents-once

either-back : Counts WithOr wide 1 (hide 1 (tell 2 (fresh 1 (start 1)) either)) 2
either-back = hide-count 1 (start 1) _ _ (tell-extends 1 (start 1) either) (λ ρ _ → (ρ , true) , inr refl , refl) (parents , lists-wide , parents-once , refl)

-- The text of the table still has three entries. Its length is no count.
either-text : size (hide 1 (tell 2 (fresh 1 (start 1)) either)) ≡ 3
either-text = refl

------------------------------------------------------------------------
-- 7. Rows and proof witnesses. Above `x` true there are two rows with `x or y`, and three
-- pairs of a row and a proof: where both are true, there are two proofs.

Proved : Set
Proved = Σ Bool λ bit → WiderSat 2 ((tt , true) , bit) either

two-proofs : Σ (WiderSat 2 ((tt , true) , true) either) λ p → Σ (WiderSat 2 ((tt , true) , true) either) λ q → p ≡ q → ⊥
two-proofs = inl refl , inr refl , inl≢inr

three-proved : Proved ≅ Three
three-proved = iso f g back forth
  where
  f : Proved → Three
  f (true  , inl _) = a
  f (true  , inr _) = b
  f (false , inl _) = c
  g : Three → Proved
  g a = true , inl refl
  g b = true , inr refl
  g c = false , inl refl
  back : (p : Proved) → g (f p) ≡ p
  back (true  , inl p) = cong (λ p → true , inl p) (unique bit-same refl p)
  back (true  , inr p) = cong (λ p → true , inr p) (unique bit-same refl p)
  back (false , inl p) = cong (λ p → false , inl p) (unique bit-same refl p)
  back (false , inr ())
  forth : (k : Three) → f (g k) ≡ k
  forth a = refl
  forth b = refl
  forth c = refl
