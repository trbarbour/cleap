{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34Q: CA34B's own translation, for answers "is x v?" and "is y v?", used for `bundle`. It
-- needs a bound for y. In a branch where x is u, that's u. So it's right where only one branch
-- asks about y, and `Fails` shows that two branches are too many.
module CA34Q.Separate where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Supplies using (Below)
open import Link.States using (decided-other)
open import CA33B.Draws using (Draw; fixed; ask; rest; walk-rest)
open import CA33Q.Names using (Piece; Said; said; short; long; answer-to; left-of; name; Named; named-below; named-small; is-named; found; rest-is-left; in-names; with-name)
open import CA34A.Bundle using (tree-at; x-at; y-at; z-at; x-y; x-z; y-z; loops; searched)
open import CA34A.Asked using (loops≡)
open import CA34B.Agree using (translate; add-name)
open import CA34Q.Mapped

------------------------------------------------------------------------
-- 1. What such answers mean for `bundle`: "y isn't v" is said of every branch. Short is x here,
-- long is y, and nothing is said about z.

all-open : Nat → Draw
all-open = left-of λ _ → nothing

as-meant : List Said → (b t c fuel : Nat) → Outcome (Nat × Nat)
as-meant l b t c fuel = loops t (left-of (answer-to l short) b) (left-of (answer-to l long)) (all-open c) fuel

-- CA34B's names, from the described draws of x and y, with u as the bound of y
separate-names : Supply → (b t c u : Nat) → List Said → Decisions
separate-names s b t c u = translate (site-x s b t c) (site-y s b t c) b u

private
  to-in-names : (s : Supply) (b t c u : Nat) (l : List Said) → separate-names s b t c u l ≡ in-names (x-at s) (y-at s) (x-y s) b u l
  to-in-names s b t c u = go
    where
    adds : (m m′ : Maybe ID) (a : _) (δ δ′ : Decisions) → m ≡ m′ → δ ≡ δ′ → add-name m a δ ≡ with-name (x-at s) (y-at s) (x-y s) b u m′ a δ′
    adds nothing  _ a δ _ refl refl = refl
    adds (just i) _ a δ _ refl refl = refl
    go : (l : List Said) → separate-names s b t c u l ≡ in-names (x-at s) (y-at s) (x-y s) b u l
    go []                   = refl
    go (said short v a ∷ l) = adds _ _ a _ _ (same-name (x-at s) b v) (go l)
    go (said long v a ∷ l)  = adds _ _ a _ _ (same-name (y-at s) u v) (go l)

  -- Nothing is decided about z.
  z-open : (s : Supply) (b u : Nat) (l : List Said) (i : ID) → Below (z-at s) i → decided i (in-names (x-at s) (y-at s) (x-y s) b u l) ≡ nothing
  z-open s b u []               i q = refl
  z-open s b u (said p v a ∷ l) i q = step p
    where
    skip : (m : Maybe ID) → ((j : ID) → m ≡ just j → i ≡ j → ⊥) → decided i (with-name (x-at s) (y-at s) (x-y s) b u m a (in-names (x-at s) (y-at s) (x-y s) b u l)) ≡ nothing
    skip nothing  h = z-open s b u l i q
    skip (just j) h = trans (decided-other i j _ _ (h j refl)) (z-open s b u l i q)
    step : (p : Piece) → decided i (in-names (x-at s) (y-at s) (x-y s) b u (said p v a ∷ l)) ≡ nothing
    step short = skip _ λ j e d → x-z s i (subst (Below (x-at s)) (sym d) (named-below b (x-at s) v (is-named b (x-at s) v j e))) q
    step long  = skip _ λ j e d → y-z s i (subst (Below (y-at s)) (sym d) (named-below u (y-at s) v (is-named u (y-at s) v j e))) q

------------------------------------------------------------------------
-- 2. The numbers that a rest still offers

Offers : (Nat → Set) → Draw → Set
Offers P (fixed v) = P v
Offers P (ask v d) = P v × Offers P d

private
  loops-offered : (t fuel : Nat) (P : Nat → Set) (dx : Draw) {dy dy′ : Nat → Draw} {dz : Draw} → Offers P dx → ((v : Nat) → P v → dy v ≡ dy′ v)
                → loops t dx dy dz fuel ≡ loops t dx dy′ dz fuel
  loops-offered t f       P (fixed v) {dy} {dy′} {dz} p       h = cong (λ d → walk-rest f d λ y f → walk-rest f dz _) (h v p)
  loops-offered t zero    P (ask v d) p       h = refl
  loops-offered t (suc f) P (ask v d) {dy} {dy′} {dz} (p , q) h = both≡ (cong (λ d → walk-rest f d λ y f → walk-rest f dz _) (h v p)) (loops-offered t f P d {dy} {dy′} {dz} q h)
    where
    both≡ : {o o′ r r′ : Outcome (Nat × Nat)} → o ≡ o′ → r ≡ r′ → join o r ≡ join o′ r′
    both≡ refl refl = refl

------------------------------------------------------------------------
-- 3. Where at most one branch asks about y, namely the one with x = u, CA34B's names say what
-- is meant. The branch x = 0 has no question.

One-branch : Nat → Draw → Set
One-branch u = Offers λ v → (v ≡ u) ⊎ (v ≡ 0)

one-branch : (l : List Said) (b t c u fuel : Nat) (s : Supply) → One-branch u (left-of (answer-to l short) b)
           → search fuel (separate-names s b t c u l) (tree-at s b t c) ≡ as-meant l b t c fuel
one-branch l b t c u fuel s only =
  trans (cong (λ δ → search fuel δ (tree-at s b t c)) (to-in-names s b t c u l))
  (trans (searched s b t c fuel δ)
  (trans (loops≡ t fuel {dy = rest δ (y-at s)} of-x (λ _ → refl) of-z)
  (loops-offered t fuel (λ v → (v ≡ u) ⊎ (v ≡ 0)) (left-of (answer-to l short) b) {dz = all-open c} only of-y)))
  where
  δ : Decisions
  δ = in-names (x-at s) (y-at s) (x-y s) b u l
  of-x : rest δ (x-at s) b ≡ left-of (answer-to l short) b
  of-x = rest-is-left b (x-at s) δ (answer-to l short) (found (x-at s) (y-at s) (x-y s) b u l short)
  of-z : rest δ (z-at s) c ≡ all-open c
  of-z = rest-is-left c (z-at s) δ (λ _ → nothing) λ v i n → z-open s b u l i (named-below c (z-at s) v n)
  of-y : (v : Nat) → (v ≡ u) ⊎ (v ≡ 0) → rest δ (y-at s) v ≡ left-of (answer-to l long) v
  of-y v (inl refl) = rest-is-left v (y-at s) δ (answer-to l long) (found (x-at s) (y-at s) (x-y s) b u l long)
  of-y v (inr refl) = refl

-- If the answers settle x, the realised bound is known.
x-settled : (l : List Said) (b t c u fuel : Nat) (s : Supply) → left-of (answer-to l short) b ≡ fixed u
          → search fuel (separate-names s b t c u l) (tree-at s b t c) ≡ as-meant l b t c fuel
x-settled l b t c u fuel s e = one-branch l b t c u fuel s (subst (One-branch u) (sym e) (inl refl))

-- If x is at most 1, there is only one branch with a question about y, whatever is said.
at-most-1 : (l : List Said) (t c fuel : Nat) (s : Supply) → search fuel (separate-names s 1 t c 1 l) (tree-at s 1 t c) ≡ as-meant l 1 t c fuel
at-most-1 l t c fuel s = one-branch l 1 t c 1 fuel s (by (answer-to l short 1) refl)
  where
  by : (d : Maybe Bool) → answer-to l short 1 ≡ d → One-branch 1 (left-of (answer-to l short) 1)
  by nothing      e = subst (One-branch 1) (sym (is-1 e)) (inl refl , inr refl)
    where
    is-1 : answer-to l short 1 ≡ nothing → left-of (answer-to l short) 1 ≡ ask 1 (fixed 0)
    is-1 e with answer-to l short 1
    ... | nothing = refl
  by (just false) e = subst (One-branch 1) (sym (is-1 e)) (inl refl)
    where
    is-1 : answer-to l short 1 ≡ just false → left-of (answer-to l short) 1 ≡ fixed 1
    is-1 e with answer-to l short 1
    ... | just false = refl
  by (just true)  e = subst (One-branch 1) (sym (is-1 e)) (inr refl)
    where
    is-1 : answer-to l short 1 ≡ just true → left-of (answer-to l short) 1 ≡ fixed 0
    is-1 e with answer-to l short 1
    ... | just true = refl
