{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36A: neither the order of the statements nor a second copy matters for a refusal. CA35B's
-- choice of the first exclusion does depend on the order. And with x at most 1, every request that
-- something meets has names.
module CA36A.Same where

open import Agda.Builtin.Nat using (_-_; _==_)
open import Kics.Base
open import Kics.Bag
open import Kics.Runtime using (_≤_)
open import CA35B.Depths using (keeps; and-left; and-right; both-true; never)
open import CA35B.Language
open import CA36A.Select

------------------------------------------------------------------------
-- 1. Requests with the same statements

Within : Request → Request → Set
Within r r′ = (a : Statement) → a ∈ r → a ∈ r′

Same : Request → Request → Set
Same r r′ = Within r r′ × Within r′ r

private
  all-hold : (r : Request) (x y : Nat) → meant r x y ≡ true → (a : Statement) → a ∈ r → holds a x y ≡ true
  all-hold []      x y e a i       = ⊥-elim i
  all-hold (c ∷ r) x y e a (inl d) = subst (λ a → holds a x y ≡ true) d (and-left (holds c x y) _ e)
  all-hold (c ∷ r) x y e a (inr i) = all-hold r x y (and-right (holds c x y) _ e) a i

  holds-all : (r : Request) (x y : Nat) → ((a : Statement) → a ∈ r → holds a x y ≡ true) → meant r x y ≡ true
  holds-all []      x y h = refl
  holds-all (c ∷ r) x y h = both-true (h c (inl refl)) (holds-all r x y λ a i → h a (inr i))

  equal-by : (a b : Bool) → (a ≡ true → b ≡ true) → (b ≡ true → a ≡ true) → a ≡ b
  equal-by true  b     f g = sym (f refl)
  equal-by false false f g = refl
  equal-by false true  f g = g refl

  in-rest : (u v : Nat) (r : Request) (a : Statement) → a ∈ without u v r → (a ∈ r) × (a ≡ not-both u v → ⊥)
  in-rest u v []      a i = ⊥-elim i
  in-rest u v (c ∷ r) a i with that u v c
  in-rest u v (c ∷ r) a i       | yes _ = let j , n = in-rest u v r a i in inr j , n
  in-rest u v (c ∷ r) a (inl e) | no n  = inl e , λ d → n (trans e d)
  in-rest u v (c ∷ r) a (inr i) | no _  = let j , n = in-rest u v r a i in inr j , n

  rest-in : (u v : Nat) (r : Request) (a : Statement) → a ∈ r → (a ≡ not-both u v → ⊥) → a ∈ without u v r
  rest-in u v []      a i n = ⊥-elim i
  rest-in u v (c ∷ r) a i n with that u v c
  rest-in u v (c ∷ r) a (inl e) n | yes d = ⊥-elim (n (trans (sym e) d))
  rest-in u v (c ∷ r) a (inr i) n | yes _ = rest-in u v r a i n
  rest-in u v (c ∷ r) a (inl e) n | no _  = inl e
  rest-in u v (c ∷ r) a (inr i) n | no _  = inr (rest-in u v r a i n)

same-meaning : (r r′ : Request) → Same r r′ → (x y : Nat) → meant r x y ≡ meant r′ x y
same-meaning r r′ (f , g) x y = equal-by (meant r x y) (meant r′ x y)
  (λ e → holds-all r′ x y λ a i → all-hold r x y e a (g a i)) (λ e → holds-all r x y λ a i → all-hold r′ x y e a (f a i))

same-rest : (u v : Nat) (r r′ : Request) → Same r r′ → Same (without u v r) (without u v r′)
same-rest u v r r′ (f , g) =
  (λ a i → let j , n = in-rest u v r a i in rest-in u v r′ a (f a j) n) , λ a i → let j , n = in-rest u v r′ a i in rest-in u v r a (g a j) n

-- Whether a request is refused depends on its statements only.
refused-alike : (r r′ : Request) (b : Nat) → Same r r′ → Refusal r b → Refusal r′ b
refused-alike r r′ b s@(f , g) (refusal un none) = refusal (fits-same _ _ b (λ x y → sym (same-meaning r r′ s x y)) un)
  λ u v i → fits-same _ _ b (λ x y → sym (same-meaning _ _ (same-rest u v r r′ s) x y)) (none u v (g _ i))

------------------------------------------------------------------------
-- 2. With x at most 1 there are three pairs, and every nonempty set of them has names.

private
  three : (p q r : Bool) → (p || (q || r)) ≡ true
        → Σ (Nat → Maybe Bool) λ f → Σ (Nat → Maybe Bool) λ d → ((keeps f 1 1 && true) ≡ p) × ((keeps f 1 0 && keeps d 1 1) ≡ q) × ((keeps f 1 0 && keeps d 1 0) ≡ r)
  three false false false ()
  three true  false false _ = (λ _ → just true) , (λ _ → nothing) , refl , refl , refl
  three true  true  false _ = (λ _ → nothing) , (λ _ → just true) , refl , refl , refl
  three true  false true  _ = (λ _ → nothing) , (λ _ → just false) , refl , refl , refl
  three true  true  true  _ = (λ _ → nothing) , (λ _ → nothing) , refl , refl , refl
  three false true  false _ = (λ _ → just false) , (λ _ → just true) , refl , refl , refl
  three false false true  _ = (λ _ → just false) , (λ _ → just false) , refl , refl , refl
  three false true  true  _ = (λ _ → just false) , (λ _ → nothing) , refl , refl , refl

  or-second : (a b : Bool) → b ≡ true → (a || b) ≡ true
  or-second true  b e = refl
  or-second false b e = e

  or-first : (a b : Bool) → a ≡ true → (a || b) ≡ true
  or-first true b e = refl
  or-first false b e = never refl (sym e)

up-to-1 : (H : Condition) (x y : Nat) → x ≤ 1 → y ≤ x → H x y ≡ true → No-names H 1 → ⊥
up-to-1 H x y x≤ y≤ e un = let f , d , p , q , r = three (H 0 0) (H 1 0) (H 1 1) (some-pair x y x≤ y≤ e) in un f d (fit f d p q r)
  where
  some-pair : (x y : Nat) → x ≤ 1 → y ≤ x → H x y ≡ true → (H 0 0 || (H 1 0 || H 1 1)) ≡ true
  some-pair zero          zero          _ _ e = or-first (H 0 0) _ e
  some-pair zero          (suc y)       _ h e = ⊥-elim h
  some-pair (suc zero)    zero          _ _ e = or-second (H 0 0) _ (or-first (H 1 0) _ e)
  some-pair (suc zero)    (suc zero)    _ _ e = or-second (H 0 0) _ (or-second (H 1 0) _ e)
  some-pair (suc zero)    (suc (suc y)) _ h e = ⊥-elim h
  some-pair (suc (suc x)) y             h _ e = ⊥-elim h
  fit : (f d : Nat → Maybe Bool) → (keeps f 1 1 && true) ≡ H 0 0 → (keeps f 1 0 && keeps d 1 1) ≡ H 1 0 → (keeps f 1 0 && keeps d 1 0) ≡ H 1 1 → Fits H 1 f d
  fit f d p q r zero          zero          _ _ = p
  fit f d p q r zero          (suc y)       _ h = ⊥-elim h
  fit f d p q r (suc zero)    zero          _ _ = q
  fit f d p q r (suc zero)    (suc zero)    _ _ = r
  fit f d p q r (suc zero)    (suc (suc y)) _ h = ⊥-elim h
  fit f d p q r (suc (suc x)) y             h _ = ⊥-elim h

up-to-0 : (H : Condition) → H 0 0 ≡ true → No-names H 0 → ⊥
up-to-0 H e un = un (λ _ → nothing) (λ _ → nothing) λ where
  zero    zero    _ _ → sym e
  zero    (suc y) _ h → ⊥-elim h
  (suc x) y       h _ → ⊥-elim h

------------------------------------------------------------------------
-- 3. With one exclusion, CA35B's plan refuses only what has to be refused. So a refusal that depends on
-- the order needs two exclusions, or two copies of one.

Refused : {r : Request} {b : Nat} → Plan r b → Set
Refused (by-names _)           = ⊥
Refused (by-guard _ _ _ _ _ _) = ⊥
Refused (no-way _)             = ⊤

Plain : Request → Set
Plain l = (u v : Nat) → not-both u v ∈ l → ⊥

private
  Left : Request → Nat → Maybe (Nat × Nat × Request) → Set
  Left r b nothing               = ⊤
  Left r b (just (u , v , rest)) = No-names (meant rest) b

  -- What CA35B's plan has found out when it refuses
  found : (r : Request) (b : Nat) → Refused (plan r b) → No-names (meant r) b × Left r b (split r)
  found r b h with names? (meant r) b
  found r b h | inl _  = ⊥-elim h
  found r b h | inr un with split r | splits r
  found r b h | inr un | nothing               | _ = un , tt
  found r b h | inr un | just (u , v , rest) | k with names? (meant rest) b
  found r b h | inr un | just (u , v , rest) | k | inl _ = ⊥-elim h
  found r b h | inr un | just (u , v , rest) | k | inr n = un , n

  nothing-out : (u v : Nat) (l : Request) → Plain l → without u v l ≡ l
  nothing-out u v []      p = refl
  nothing-out u v (a ∷ l) p with that u v a
  ... | yes e = ⊥-elim (p u v (inl e))
  ... | no _  = cong (a ∷_) (nothing-out u v l λ m n i → p m n (inr i))

  its-place : (l m : Request) (u v : Nat) → Plain l → split (l ++ (not-both u v ∷ m)) ≡ just (u , v , l ++ m)
  its-place []                 m u v p = refl
  its-place (x-equals _ ∷ l)   m u v p rewrite its-place l m u v (λ m n i → p m n (inr i)) = refl
  its-place (x-differs _ ∷ l)  m u v p rewrite its-place l m u v (λ m n i → p m n (inr i)) = refl
  its-place (y-equals _ ∷ l)   m u v p rewrite its-place l m u v (λ m n i → p m n (inr i)) = refl
  its-place (y-differs _ ∷ l)  m u v p rewrite its-place l m u v (λ m n i → p m n (inr i)) = refl
  its-place (y-less _ ∷ l)     m u v p rewrite its-place l m u v (λ m n i → p m n (inr i)) = refl
  its-place (y-not-less _ ∷ l) m u v p rewrite its-place l m u v (λ m n i → p m n (inr i)) = refl
  its-place (not-both a c ∷ l) m u v p = ⊥-elim (p a c (inl refl))

  in-parts : (l m : Request) (a c : Statement) → c ∈ (l ++ (a ∷ m)) → (c ∈ l) ⊎ ((a ≡ c) ⊎ (c ∈ m))
  in-parts []      m a c i       = inr i
  in-parts (d ∷ l) m a c (inl e) = inl (inl e)
  in-parts (d ∷ l) m a c (inr i) = by (in-parts l m a c i)
    where
    by : (c ∈ l) ⊎ ((a ≡ c) ⊎ (c ∈ m)) → (c ∈ (d ∷ l)) ⊎ ((a ≡ c) ⊎ (c ∈ m))
    by (inl i) = inl (inr i)
    by (inr k) = inr k

one-exclusion : (l m : Request) (u v b : Nat) → Plain l → Plain m → Refused (plan (l ++ (not-both u v ∷ m)) b) → Refusal (l ++ (not-both u v ∷ m)) b
one-exclusion l m u v b p q h = refusal (fst n) λ u′ v′ i → by u′ v′ (in-parts l m _ _ i)
  where
  r = l ++ (not-both u v ∷ m)
  n = found r b h
  bare : without u v r ≡ (l ++ m)
  bare = trans (gone l) (nothing-out u v (l ++ m) plain)
    where
    gone : (l : Request) → without u v (l ++ (not-both u v ∷ m)) ≡ without u v (l ++ m)
    gone [] with that u v (not-both u v)
    ... | yes _ = refl
    ... | no n  = ⊥-elim (n refl)
    gone (a ∷ l) with that u v a
    ... | yes _ = gone l
    ... | no _  = cong (a ∷_) (gone l)
    plain : Plain (l ++ m)
    plain a c i = go l (λ i → p a c i) i
      where
      go : (l : Request) → (not-both a c ∈ l → ⊥) → not-both a c ∈ (l ++ m) → ⊥
      go []      p i       = q a c i
      go (d ∷ l) p (inl e) = p (inl e)
      go (d ∷ l) p (inr i) = go l (λ i → p (inr i)) i
  rest : No-names (meant (without u v r)) b
  rest = subst (λ r → No-names (meant r) b) (sym bare) (subst (Left r b) (its-place l m u v p) (snd n))
  by : (u′ v′ : Nat) → (not-both u′ v′ ∈ l) ⊎ ((not-both u v ≡ not-both u′ v′) ⊎ (not-both u′ v′ ∈ m)) → No-names (meant (without u′ v′ r)) b
  by u′ v′ (inl i)       = ⊥-elim (p u′ v′ i)
  by u′ v′ (inr (inl e)) = subst At e rest
    where
    At : Statement → Set
    At (not-both u v) = No-names (meant (without u v r)) b
    At _              = ⊤
  by u′ v′ (inr (inr i)) = ⊥-elim (q u′ v′ i)
