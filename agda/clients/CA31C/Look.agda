{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31C, the hunt in the guard alone, CA30B's tree. A path that it finds is a witness
-- of CA29S. If it says that there is none, there is none. If it stops, nothing is known.
-- One probe that may decide all keys at once is CA30B's decision.
module CA31C.Look where

open import Agda.Builtin.Nat using (_<_)
open import Kics.Base
open import Kics.Bag using (sym; trans; subst)
open import Kics.Runtime using (ID; Decisions; _≤_)
open import CA15E.Assignments using (Assignment; Agrees)
open import CA18B.Hints using (items)
open import CA18B.Justified using (Coveredᵀ)
open import CA19F.Program using (Point)
open import CA20F.Support using (support; read)
open import CA22L.Cost using (Once; price; distinct-once)
open import CA27B.Path using (Asks-all)
open import CA28O.Way using (Decided)
open import CA29S.Meet using (Witness)
open import CA30B.Guard using (alone; alone-covered; alone-asks; alone-meets; some-witness?)
open import CA30C.Use using (shown)
open import CA31C.Hunt

-- What is looked for: a path that keeps to the decisions and is a witness after them
A-witness : Decisions → Point → Set
A-witness δ P = Σ Assignment λ e → Agrees δ e × Witness δ e P

-- The number of open keys that are decided at once, and the guide
-- `ks` is the list of the evidence, however it was made.
module _ (r : Nat) (g : Assignment) (t : Nat) (P : Point) (ks : List ID) (same : ks ≡ support P) (δ : Decisions) where

  private
    once : Once ks
    once = subst Once (sym same) (distinct-once (read (Point.numbers P) (items (Point.sum P))))

    whole : Part ks once r g
    whole = part δ (alone t P) (price ks δ) (subst (λ js → Coveredᵀ js (alone t P)) (sym same) (alone-covered t P)) refl

    to : Some ks once r g (whole ∷ []) → A-witness δ P
    to (inl (e , a , q)) = e , a , alone-meets t P δ e (subst (λ js → Asks-all e δ (alone t P) js) same q)
    to (inr ())

    from : A-witness δ P → Some ks once r g (whole ∷ [])
    from (e , a , w) = inl (e , a , subst (λ js → Asks-all e δ (alone t P) js) (sym same) (alone-asks t P δ e w))

  look : Nat → Reply (A-witness δ P)
  look n = carried to from (hunt ks once r g n (whole ∷ []))

  ------------------------------------------------------------------------
  -- With as many probes as the guard has ways, it knows.
  look-enough : (n : Nat) → ways (alone t P) ≤ n → Knows (look n)
  look-enough n h = still-knows to from (hunt ks once r g n (whole ∷ []))
    (enough ks once r g n (whole ∷ []) (subst (_≤ n) (nil (ways (alone t P))) h))
    where
    nil : (a : Nat) → a ≡ a + zero
    nil zero    = refl
    nil (suc a) = by (nil a)
      where
      by : {m n : Nat} → m ≡ n → suc m ≡ suc n
      by refl = refl

  -- If the guide is a witness, the first probe finds one.
  look-guide : (n : Nat) → Agrees δ g → Witness δ g P → Found (look (suc n))
  look-guide n a w = still-found to from (hunt ks once r g (suc n) (whole ∷ []))
    (good-guide ks once r g n whole [] (a , subst (λ js → Asks-all g δ (alone t P) js) (sym same) (alone-asks t P δ g w)))

  -- If no more keys are open than are decided at once, one probe is CA30B's decision.
  look-few : (n : Nat) → price ks δ ≤ r → Knows (look (suc n))
  look-few n h = still-knows to from (hunt ks once r g (suc n) (whole ∷ [])) (few-enough ks once r g n whole h)

  -- Whenever it knows, it says what CA30B's decision says.
  look-as-CA30B : (n : Nat) → Knows (look n) → is-path (look n) ≡ shown (some-witness? t P δ)
  look-as-CA30B n = as-decided (look n) (some-witness? t P δ)
