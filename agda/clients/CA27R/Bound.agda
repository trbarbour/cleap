{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27R, what the forecast says about the entries. CA26N bounds them by the allowance for
-- each success of the first tree. If the criterion has seen that the shared draws come first,
-- they are at most the allowance for each way through these draws, however many successes there are.
module CA27R.Bound where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime
open import Kics.Supplies using (_occurs-in_)
open import Kics.Types using (Pairᴸ ; pairᴸ ; observeNat)
open import Link.States using (sameID-true)
open import CA13I.Keys using (keys ; known ; insert ; insertB ; merge)
open import CA20L.Priced using (values)
open import CA21N.Split using (observed-key)
open import CA22K.Condition using (trimmed ; trimmedC)
open import CA22K.Tests using (distinct)
open import CA24N.Reach using (size)
open import CA24N.Reuse using (its-keys)
open import CA26M.Count using (records ; counted ; countedC ; closed ; used ; ≤-trans ; module Numbers)
open Numbers using (≤-plus ; +-zero ; +-assoc ; crossed)
open import CA26M.Forecast using (Foreseen ; foreseen-records ; Tight)
open import CA26M.Order using (tops)
open import CA26N.Building using (entries-bounded)
open import CA26N.Scoped using (module Limited-pairs ; times ; successes)
open import CA27R.Choice

private variable
  A B : Set

------------------------------------------------------------------------
-- CA26N's entries against CA26M's records. Both go through the first tree in the same way.

module _ {A B : Set} (l : Nat) (relevant : ID → Bool) (δ : Decisions) (u : Tree B) where
  open Limited-pairs {A} {B} using (module InScope)
  open InScope l relevant δ u using (costs ; costsC ; beyond ; whole-cost ; cost-for ; if-used)

  private
    times-+ : (a b : Nat) → times (a + b) l ≡ times a l + times b l
    times-+ zero    b = refl
    times-+ (suc a) b = trans (cong (l +_) (times-+ a b)) (sym (+-assoc l (times a l) (times b l)))

    -- What was made is paid by the records at their end, and the same successes use the one in scope.
    Covered : Nat × Nat → Nat × Nat → Set
    Covered (c , a) (r , b) = (c ≤ times r l) × (a ≡ b)

    one-record : (a n : Nat) (rel : Decisions) → if-used a (cost-for n rel) ≤ times (used a) l
    one-record zero    n rel = tt
    one-record (suc a) n rel = subst (cost-for n rel ≤_) (sym (+-zero l)) (entries-bounded (λ _ b → b) l n 0 [] (rel ++ δ) u)

    ended : (c a r b n : Nat) (rel : Decisions) → Covered (c , a) (r , b) → c + if-used a (cost-for n rel) ≤ times (r + used b) l
    ended c a r b n rel (p , refl) = subst (c + if-used a (cost-for n rel) ≤_) (sym (times-+ r (used a)))
      (≤-plus c (times r l) (if-used a (cost-for n rel)) (times (used a) l) p (one-record a n rel))

    same-sum : {a b c d : Nat} → a ≡ b → c ≡ d → a + c ≡ b + d
    same-sum refl refl = refl

    covered  : (n : Nat) (rel ε : Decisions) (t : Tree A) → Covered (costs n rel ε t) (counted relevant n ε t)
    coveredC : (d : Maybe Bool) (n : Nat) (rel ε : Decisions) (i : ID) (t t′ : Tree A) → Covered (costsC d n rel ε i t t′) (countedC relevant d n ε i t t′)
    covered-side : (c : Bool) (n : Nat) (i : ID) (b : Bool) (rel ε : Decisions) (t : Tree A) → Covered (beyond c n i b rel ε t) (closed c (counted relevant n ((i , b) ∷ ε) t))
    covered n rel ε (ret a)         = tt , refl
    covered n rel ε (choice i t t′) = coveredC (decided i ε) n rel ε i t t′
    covered n rel ε fail            = tt , refl
    coveredC (just false) n       rel ε i t t′ = covered n rel ε t
    coveredC (just true)  n       rel ε i t t′ = covered n rel ε t′
    coveredC nothing      zero    rel ε i t t′ = tt , refl
    coveredC nothing      (suc n) rel ε i t t′ = by (covered-side (relevant i) n i false rel ε t) (covered-side (relevant i) n i true rel ε t′)
      where
      X = beyond (relevant i) n i false rel ε t
      Y = beyond (relevant i) n i true rel ε t′
      P = closed (relevant i) (counted relevant n ((i , false) ∷ ε) t)
      Q = closed (relevant i) (counted relevant n ((i , true) ∷ ε) t′)
      by : Covered X P → Covered Y Q → Covered (fst X + fst Y , snd X + snd Y) (fst P + fst Q , snd P + snd Q)
      by (p , e) (q , e′) = subst (fst X + fst Y ≤_) (sym (times-+ (fst P) (fst Q))) (≤-plus (fst X) (times (fst P) l) (fst Y) (times (fst Q) l) p q) , same-sum e e′
    covered-side true  n i b rel ε t = ended (fst X) (snd X) (fst P) (snd P) n ((i , b) ∷ rel) (covered n ((i , b) ∷ rel) ((i , b) ∷ ε) t) , refl
      where
      X = costs n ((i , b) ∷ rel) ((i , b) ∷ ε) t
      P = counted relevant n ((i , b) ∷ ε) t
    covered-side false n i b rel ε t = covered n rel ((i , b) ∷ ε) t

  by-records : (n : Nat) (t : Tree A) → whole-cost n t ≤ times (records relevant n δ t) l
  by-records n t = ended (fst X) (snd X) (fst P) (snd P) n [] (covered n [] δ t)
    where
    X = costs n [] δ t
    P = counted relevant n δ t

------------------------------------------------------------------------
-- A noted key is one of the second tree.

private
  known-++ : (i : ID) (ks js : List ID) → known i (ks ++ js) ≡ true → (known i ks ≡ true) ⊎ (known i js ≡ true)
  known-++ i []       js e = inr e
  known-++ i (k ∷ ks) js e = by (sameID i k) e
    where
    by : (b : Bool) → (b || known i (ks ++ js)) ≡ true → ((b || known i ks) ≡ true) ⊎ (known i js ≡ true)
    by true  e = inl refl
    by false e = known-++ i ks js e

  key-there : (i : ID) (t : Tree B) → known i (keys t) ≡ true → i occurs-in t
  key-there i (ret _)        ()
  key-there i (choice k l r) e = by (sameID i k) refl e
    where
    side : (known i (keys l) ≡ true) ⊎ (known i (keys r) ≡ true) → i occurs-in choice k l r
    side (inl q) = inr (inl (key-there i l q))
    side (inr q) = inr (inr (key-there i r q))
    by : (b : Bool) → sameID i k ≡ b → (b || known i (keys l ++ keys r)) ≡ true → i occurs-in choice k l r
    by true  s e = inl (sameID-true i k s)
    by false s e = side (known-++ i (keys l) (keys r) e)
  key-there i fail           ()

  merged : (i : ID) (ks : List ID) → known i (merge ks []) ≡ true → known i ks ≡ true
  merged i (k ∷ ks) e = by (known k (merge ks [])) e
    where
    or-later : (b : Bool) → known i ks ≡ true → (b || known i ks) ≡ true
    or-later true  q = refl
    or-later false q = q
    first : (b : Bool) → (b || known i (merge ks [])) ≡ true → (b || known i ks) ≡ true
    first true  q = refl
    first false q = merged i ks q
    by : (c : Bool) → known i (insertB c k (merge ks [])) ≡ true → (sameID i k || known i ks) ≡ true
    by true  q = or-later (sameID i k) (merged i ks q)
    by false q = first (sameID i k) q

  in-reach  : (n : Nat) (δ : Decisions) (i : ID) (t : Tree B) → i occurs-in trimmed n δ t → i occurs-in t
  in-reachC : (d : Maybe Bool) (n : Nat) (δ : Decisions) (i j : ID) (l r : Tree B) → i occurs-in trimmedC d n δ j l r → i occurs-in choice j l r
  in-reach n δ i (choice j l r) o = in-reachC (decided j δ) n δ i j l r o
  in-reachC (just false) n       δ i j l r (inl e)        = inl e
  in-reachC (just false) n       δ i j l r (inr (inl o))  = inr (inl (in-reach n δ i l o))
  in-reachC (just false) n       δ i j l r (inr (inr ()))
  in-reachC (just true)  n       δ i j l r (inl e)        = inl e
  in-reachC (just true)  n       δ i j l r (inr (inl ()))
  in-reachC (just true)  n       δ i j l r (inr (inr o))  = inr (inr (in-reach n δ i r o))
  in-reachC nothing      zero    δ i j l r (inl e)        = inl e
  in-reachC nothing      zero    δ i j l r (inr (inl ()))
  in-reachC nothing      zero    δ i j l r (inr (inr ()))
  in-reachC nothing      (suc n) δ i j l r (inl e)        = inl e
  in-reachC nothing      (suc n) δ i j l r (inr (inl o))  = inr (inl (in-reach n ((j , false) ∷ δ) i l o))
  in-reachC nothing      (suc n) δ i j l r (inr (inr o))  = inr (inr (in-reach n ((j , true) ∷ δ) i r o))

noted-there : (n : Nat) (δ : Decisions) (u : Tree B) (i : ID) → its-keys (trimmed n δ u) i ≡ true → i occurs-in u
noted-there n δ u i e = in-reach n δ i u (key-there i (trimmed n δ u) (merged i (keys (trimmed n δ u)) e))

------------------------------------------------------------------------
-- The bound, for every product, allowance, fuel and decisions of the caller. The premise is
-- what `CA26M.Forecast.foreseen` gives when the criterion says anything but `unknown`.

private
  more-room : (l a b : Nat) → a ≤ b → times a l ≤ times b l
  more-room l zero    b       p  = tt
  more-room l (suc a) zero    ()
  more-room l (suc a) (suc b) p  = ≤-plus l l (times a l) (times b l) (≤-refl l) (more-room l a b p)

module _ {v : Pairᴸ} (f : Foreseen v) (l n : Nat) (δ : Decisions) where
  open Foreseen f

  ways : Nat
  ways = successes n δ (tops draw)

  private
    t = observeNat field₁
    u = observeNat field₂

    tight : Tight (its-keys (trimmed n δ u)) field₂
    tight i e = observed-key i field₂ (noted-there n δ u i e)

    by-ways : Limited-pairs.in-scope-cost l n δ t u ≤ times ways l
    by-ways = ≤-trans (Limited-pairs.in-scope-cost l n δ t u) (times (records (its-keys (trimmed n δ u)) n δ t) l) (times ways l)
      (by-records l (its-keys (trimmed n δ u)) δ (trimmed n δ u) n t)
      (more-room l (records (its-keys (trimmed n δ u)) n δ t) ways (foreseen-records f (its-keys (trimmed n δ u)) tight n δ))

  entries-foreseen : (p : Product) → entries p l n δ (fst (fields v)) (snd (fields v)) ≤ times ways l
  entries-foreseen p = subst (λ v → entries p l n δ (fst (fields v)) (snd (fields v)) ≤ times ways l) (sym is-pair) (by p)
    where
    by : (p : Product) → entries p l n δ t u ≤ times ways l
    by ordinary = tt
    by limited  = by-ways
