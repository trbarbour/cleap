{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29T, the draws as the generator makes them, `upToᴸ s (numᴸ n)` at supplies of their
-- own. Their keys are all different, and a program that reads them one after the other to the
-- end has the tree of `CA29T.Price`. So its exact price is the bill.
module CA29T.Draws where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run)
open import Kics.Types
open import Kics.Examples using (upToᴸ)
open import Search.Programs using (numᴸ)
open import CA15E.Assignments using (same-key)
open import CA28C.Draw using (draw-tree; ladder-apart)
open import CA28C.Hides using (Fresh; Apart)
open import CA28C.Price
open import CA29T.Exact
open import CA29T.Price

------------------------------------------------------------------------
-- 1. Different supplies make different keys.

private
  -- The key was made from this supply: the supply is its end.
  From : Supply → ID → Set
  From s []      = s ≡ []
  From s (b ∷ i) = (s ≡ b ∷ i) ⊎ From s i

  All-from : Supply → List ID → Set
  All-from s []       = ⊤
  All-from s (i ∷ is) = From s i × All-from s is

  rest : ID → ID
  rest []      = []
  rest (_ ∷ i) = i

  long : ID → Nat
  long []      = 0
  long (_ ∷ i) = suc (long i)

  not-shorter : (a : Nat) → suc a ≤ a → ⊥
  not-shorter (suc a) p = not-shorter a p

  no-longer : (s i : ID) → From s i → long s ≤ long i
  no-longer .[] []      refl       = tt
  no-longer s   (b ∷ i) (inl e)    = subst (λ t → long s ≤ long t) e (≤-refl (long s))
  no-longer s   (b ∷ i) (inr f)    = ≤-suc (long s) (long i) (no-longer s i f)

  itself : (s : Supply) → From s s
  itself []      = refl
  itself (b ∷ s) = inl refl

  above : (b : Bool) (s : Supply) (i : ID) → From (b ∷ s) i → From s i
  above b s []      ()
  above b s (c ∷ i) (inl e)    = inr (subst (From s) (cong rest e) (itself s))
  above b s (c ∷ i) (inr f)    = inr (above b s i f)

  not-both : (s : Supply) (i : ID) → From (left s) i → From (right s) i → ⊥
  not-both s []      ()
  not-both s (b ∷ i) (inr f) (inr g) = not-both s i f g
  not-both s (b ∷ i) (inl e) (inr g) = not-shorter (long s) (no-longer (right s) s (subst (From (right s)) (sym (cong rest e)) g))
  not-both s (b ∷ i) (inr f) (inl e) = not-shorter (long s) (no-longer (left s) s (subst (From (left s)) (sym (cong rest e)) f))
  not-both s (b ∷ i) (inl e) (inl g) = differ (cong first (trans e (sym g)))
    where
    first : ID → Bool
    first []      = false
    first (b ∷ _) = b
    differ : false ≡ true → ⊥
    differ ()

  all-above : (b : Bool) (s : Supply) (is : List ID) → All-from (b ∷ s) is → All-from s is
  all-above b s []       h       = tt
  all-above b s (i ∷ is) (f , h) = above b s i f , all-above b s is h

  ladder-from : (n : Nat) (s : Supply) → All-from s (ladder n s)
  ladder-from zero    s = tt
  ladder-from (suc n) s = itself s , all-above true s _ (all-above false (right s) _ (ladder-from n (left (right s))))

  all-joined : (s : Supply) (is js : List ID) → All-from s is → All-from s js → All-from s (is ++ js)
  all-joined s []       js _       k = k
  all-joined s (_ ∷ is) js (f , h) k = f , all-joined s is js h k

  plan-from : (ns : List Nat) (s : Supply) → All-from s (joined (plan ns s))
  plan-from []       s = tt
  plan-from (n ∷ ns) s = all-joined s (ladder n (left s)) _ (all-above false s _ (ladder-from n (left s))) (all-above true s _ (plan-from ns (right s)))

  fresh-there : (s : Supply) (i : ID) (js : List ID) → From (left s) i → All-from (right s) js → Fresh i js
  fresh-there s i []       f h       = tt
  fresh-there s i (j ∷ js) f (g , h) = by (sameID j i) refl , fresh-there s i js f h
    where
    by : (b : Bool) → sameID j i ≡ b → sameID j i ≡ false
    by false e = e
    by true  e = ⊥-elim (not-both s i f (subst (From (right s)) (same-key j i e) g))

  fresh-joined : (i : ID) (is js : List ID) → Fresh i is → Fresh i js → Fresh i (is ++ js)
  fresh-joined i []       js f       g = g
  fresh-joined i (_ ∷ is) js (e , f) g = e , fresh-joined i is js f g

  apart-joined : (s : Supply) (is js : List ID) → All-from (left s) is → Apart is → All-from (right s) js → Apart js → Apart (is ++ js)
  apart-joined s []       js h       a       k b = b
  apart-joined s (i ∷ is) js (f , h) (g , a) k b = fresh-joined i is js g (fresh-there s i js f k) , apart-joined s is js h a k b

plan-apart : (ns : List Nat) (s : Supply) → Apart (joined (plan ns s))
plan-apart []       s = tt
plan-apart (n ∷ ns) s = apart-joined s (ladder n (left s)) (joined (plan ns (right s))) (ladder-from n (left s)) (ladder-apart n (left s)) (plan-from ns (right s)) (plan-apart ns (right s))

------------------------------------------------------------------------
-- 2. Programs that read each draw to its end

bind-alike : {A B : Set} (T : Tree A) {f g : A → Tree B} → ((a : A) → f a ≡ g a) → (T >>=ᵀ f) ≡ (T >>=ᵀ g)
bind-alike (ret a)        h = h a
bind-alike (choice i l r) h = trans (cong (λ L → choice i L (r >>=ᵀ _)) (bind-alike l h)) (cong (choice i (l >>=ᵀ _)) (bind-alike r h))
bind-alike fail           h = refl

draws : List Nat → Supply → List Natᴸ
draws []       s = []
draws (n ∷ ns) s = upToᴸ (left s) (numᴸ n) ∷ draws ns (right s)

-- One number after the other, to its end
read-all : List Natᴸ → List Nat → Tree (List Nat)
read-all []       vs = ret vs
read-all (a ∷ as) vs = observeNat a >>=ᵀ λ v → read-all as (v ∷ vs)

read-is-drawn : (ns : List Nat) (s : Supply) (vs : List Nat) → read-all (draws ns s) vs ≡ drawn always (λ vs → vs) (plan ns s) vs
read-is-drawn []       s vs = refl
read-is-drawn (n ∷ ns) s vs = trans (cong (_>>=ᵀ λ v → read-all (draws ns (right s)) (v ∷ vs)) (draw-tree n (left s)))
  (bind-alike (rungs (ladder n (left s))) λ v → read-is-drawn ns (right s) (v ∷ vs))

-- The prices of the draws add up, after any decisions.
prices-add-up : (ns : List Nat) (s : Supply) (δ : Decisions) (m : Nat)
              → (Exhausted (status (search m δ (read-all (draws ns s) []))) → bill δ (plan ns s) ≤ m) × (bill δ (plan ns s) ≤ m → Exhausted (status (search m δ (read-all (draws ns s) []))))
prices-add-up ns s δ m = subst (λ T → (Exhausted (status (search m δ T)) → bill δ (plan ns s) ≤ m) × (bill δ (plan ns s) ≤ m → Exhausted (status (search m δ T))))
  (sym (read-is-drawn ns s [])) (exact-bill (λ vs → vs) δ (plan ns s) [] (plan-apart ns s) m)

------------------------------------------------------------------------
-- 3. The generated observer of a pair is such a program, whatever the supplies are.

as-pair : List Nat → Nat × Nat
as-pair (y ∷ x ∷ _) = x , y
as-pair _           = 0 , 0

pair-is-drawn : (n k : Nat) (s t : Supply) → observePair (pairᴸ (upToᴸ s (numᴸ n)) (upToᴸ t (numᴸ k))) ≡ drawn always as-pair (ladder n s ∷ ladder k t ∷ []) []
pair-is-drawn n k s t = trans (cong (_>>=ᵀ λ x → observeNat (upToᴸ t (numᴸ k)) >>=ᵀ λ y → ret (x , y)) (draw-tree n s))
  (bind-alike (rungs (ladder n s)) λ x → cong (_>>=ᵀ λ y → ret (x , y)) (draw-tree k t))

pair-price : (n k : Nat) (s t : Supply) → Apart (ladder n s ++ (ladder k t ++ [])) → (δ : Decisions) (m : Nat) → let T = observePair (pairᴸ (upToᴸ s (numᴸ n)) (upToᴸ t (numᴸ k))) in
             (Exhausted (status (search m δ T)) → bill δ (ladder n s ∷ ladder k t ∷ []) ≤ m) × (bill δ (ladder n s ∷ ladder k t ∷ []) ≤ m → Exhausted (status (search m δ T)))
pair-price n k s t a δ m = subst (λ T → (Exhausted (status (search m δ T)) → bill δ rows ≤ m) × (bill δ rows ≤ m → Exhausted (status (search m δ T))))
  (sym (pair-is-drawn n k s t)) (exact-bill as-pair δ rows [] a m)
  where rows = ladder n s ∷ ladder k t ∷ []

-- A pair may read keys twice. The bill is still enough.
pair-enough : (n k : Nat) (s t : Supply) (δ : Decisions) (m : Nat) → bill δ (ladder n s ∷ ladder k t ∷ []) ≤ m
            → Exhausted (status (search m δ (observePair (pairᴸ (upToᴸ s (numᴸ n)) (upToᴸ t (numᴸ k))))))
pair-enough n k s t δ m p = subst (λ T → Exhausted (status (search m δ T))) (sym (pair-is-drawn n k s t)) (enough always as-pair m δ (ladder n s ∷ ladder k t ∷ []) [] p)
