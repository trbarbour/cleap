{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34A: first answers for `bundle` in the source's words, and their names. For x and z a
-- question is "is it v?", as in CA33Q. For y, whose bound is the x of the branch, the search
-- keeps one name for "is y the k-th number below x?" in ALL branches. So that's the question
-- that is supported, and an answer to it is not local to one branch.
module CA34A.Asked where

open import Agda.Builtin.Nat using (_-_)
open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Supplies using (Below; own; below-left; below-right; own-right)
open import Link.States using (decided-here; decided-other)
open import CA10F.Closed using (next)
open import CA31A.Stock using (Answer; yes; no)
open import CA33B.Draws using (Draw; rest; walk-rest)
open import CA33Q.Names using (as-bool; left-of; name; Named; named-below; named-small; one-question; the-name; is-named; rest-is-left)
open import CA34A.Bundle

------------------------------------------------------------------------
-- 1. Questions and answers

data Question : Set where
  x-is y-below-x z-is : Nat → Question      -- y-below-x k: is y equal to x less k?

private
  number : Question → Nat
  number (x-is v)      = v
  number (y-below-x k) = k
  number (z-is v)      = v

  same : (p q : Question) → Dec (p ≡ q)
  same (x-is v) (x-is w) with v ≟ w
  ... | yes e = yes (cong x-is e)
  ... | no n  = no λ e → n (cong number e)
  same (y-below-x v) (y-below-x w) with v ≟ w
  ... | yes e = yes (cong y-below-x e)
  ... | no n  = no λ e → n (cong number e)
  same (z-is v) (z-is w) with v ≟ w
  ... | yes e = yes (cong z-is e)
  ... | no n  = no λ e → n (cong number e)
  same (x-is _) (y-below-x _) = no λ ()
  same (x-is _) (z-is _)      = no λ ()
  same (y-below-x _) (x-is _) = no λ ()
  same (y-below-x _) (z-is _) = no λ ()
  same (z-is _) (x-is _)      = no λ ()
  same (z-is _) (y-below-x _) = no λ ()

  if-yes : {P A : Set} → Dec P → A → A → A
  if-yes (yes _) a b = a
  if-yes (no _)  a b = b

Said : Set
Said = List (Question × Answer)

-- The first answer to a question counts, as in the runtime.
answer-to : Said → Question → Maybe Bool
answer-to []            q = nothing
answer-to ((p , a) ∷ l) q = if-yes (same q p) (just (as-bool a)) (answer-to l q)

------------------------------------------------------------------------
-- 2. The k-th question of a draw

deep : Nat → Supply → Supply
deep zero    s = s
deep (suc k) s = deep k (next s)

private
  below-next : (s : Supply) {i : ID} → Below (next s) i → Below s i
  below-next s b = below-right s (below-left (right s) b)

  not-next : (s : Supply) → Below (next s) s → ⊥
  not-next s b = own-right s (below-left (right s) b)

  less-self : (m : Nat) → 0 ≡ (m - m)
  less-self zero    = refl
  less-self (suc m) = less-self m

  one-more : (m v : Nat) → v ≤ m → suc (m - v) ≡ (suc m - v)
  one-more m       zero    p = refl
  one-more (suc m) (suc v) p = one-more m v p

deep-below : (k : Nat) (s : Supply) → Below s (deep k s)
deep-below zero    s = own s
deep-below (suc k) s = below-next s (deep-below k (next s))

deep-apart : (j k : Nat) (s : Supply) → deep j s ≡ deep k s → j ≡ k
deep-apart zero    zero    s e = refl
deep-apart zero    (suc k) s e = ⊥-elim (not-next s (subst (Below (next s)) (sym e) (deep-below k (next s))))
deep-apart (suc j) zero    s e = ⊥-elim (not-next s (subst (Below (next s)) e (deep-below j (next s))))
deep-apart (suc j) (suc k) s e = cong suc (deep-apart j k (next s) e)

-- In a draw up to m, the question "is it v?" is the one with the number m less v.
named-deep : (m : Nat) (s : Supply) (v : Nat) {i : ID} → Named s m v i → i ≡ deep (m - v) s
named-deep (suc m) s v (inl (refl , e)) = trans e (cong (λ k → deep k s) (less-self m))
named-deep (suc m) s v (inr n)          = trans (named-deep m (next s) v n) (cong (λ k → deep k s) (one-more m v (named-small m (next s) v n)))

-- The other way round: the k-th question is there in a draw up to k + suc v, and offers suc v.
deep-named : (k v : Nat) (s : Supply) → Named s (k + suc v) (suc v) (deep k s)
deep-named zero    v s = inl (refl , refl)
deep-named (suc k) v s = inr (deep-named k v (next s))

------------------------------------------------------------------------
-- 3. The names of answers at the supply s

key : (s : Supply) (b c : Nat) → Question → Maybe ID
key s b c (x-is v)      = name (x-at s) b v
key s b c (y-below-x k) = just (deep k (y-at s))
key s b c (z-is v)      = name (z-at s) c v

with-name : Maybe ID → Answer → Decisions → Decisions
with-name nothing  a δ = δ
with-name (just i) a δ = (i , as-bool a) ∷ δ

names-at : (s : Supply) (b c : Nat) → Said → Decisions
names-at s b c []            = []
names-at s b c ((q , a) ∷ l) = with-name (key s b c q) a (names-at s b c l)

private
  is : {i j : ID} → just i ≡ just j → i ≡ j
  is {i} e = cong (or i) e
    where
    or : ID → Maybe ID → ID
    or i (just j) = j
    or i nothing  = i

module _ (s : Supply) (b c : Nat) where

  private
    in-x : (v : Nat) (i : ID) → key s b c (x-is v) ≡ just i → Below (x-at s) i
    in-x v i e = named-below b (x-at s) v (is-named b (x-at s) v i e)
    in-y : (k : Nat) (i : ID) → key s b c (y-below-x k) ≡ just i → Below (y-at s) i
    in-y k i e = subst (Below (y-at s)) (is e) (deep-below k (y-at s))
    in-z : (v : Nat) (i : ID) → key s b c (z-is v) ≡ just i → Below (z-at s) i
    in-z v i e = named-below c (z-at s) v (is-named c (z-at s) v i e)

  -- Supported questions never share a name.
  no-alias : (p q : Question) (i : ID) → key s b c p ≡ just i → key s b c q ≡ just i → p ≡ q
  no-alias (x-is v)      (x-is w)      i d e = cong x-is (one-question b (x-at s) v w (is-named b (x-at s) v i d) (is-named b (x-at s) w i e))
  no-alias (y-below-x j) (y-below-x k) i d e = cong y-below-x (deep-apart j k (y-at s) (trans (is d) (sym (is e))))
  no-alias (z-is v)      (z-is w)      i d e = cong z-is (one-question c (z-at s) v w (is-named c (z-at s) v i d) (is-named c (z-at s) w i e))
  no-alias (x-is v)      (y-below-x k) i d e = ⊥-elim (x-y s i (in-x v i d) (in-y k i e))
  no-alias (x-is v)      (z-is w)      i d e = ⊥-elim (x-z s i (in-x v i d) (in-z w i e))
  no-alias (y-below-x k) (x-is v)      i d e = ⊥-elim (x-y s i (in-x v i e) (in-y k i d))
  no-alias (y-below-x k) (z-is w)      i d e = ⊥-elim (y-z s i (in-y k i d) (in-z w i e))
  no-alias (z-is w)      (x-is v)      i d e = ⊥-elim (x-z s i (in-x v i e) (in-z w i d))
  no-alias (z-is w)      (y-below-x k) i d e = ⊥-elim (y-z s i (in-y k i e) (in-z w i d))

  -- The runtime finds under a name what was said about the question.
  found : (l : Said) (q : Question) (i : ID) → key s b c q ≡ just i → decided i (names-at s b c l) ≡ answer-to l q
  found []            q i e = refl
  found ((p , a) ∷ l) q i e with same q p
  ... | yes d = subst (λ m → decided i (with-name m a (names-at s b c l)) ≡ just (as-bool a)) (trans (sym e) (cong (key s b c) d)) (decided-here i (as-bool a) (names-at s b c l))
  ... | no n  = other (key s b c p) refl
    where
    other : (m : Maybe ID) → key s b c p ≡ m → decided i (with-name m a (names-at s b c l)) ≡ answer-to l q
    other nothing  d = found l q i e
    other (just j) d = trans (decided-other i j (as-bool a) (names-at s b c l) λ x → n (no-alias q p i e (trans d (cong just (sym x))))) (found l q i e)

------------------------------------------------------------------------
-- 4. What the answers leave of the three draws, in the source's words

x-left z-left y-left : Said → Nat → Draw
x-left l b = left-of (λ v → answer-to l (x-is v)) b
y-left l x = left-of (λ v → answer-to l (y-below-x (x - v))) x      -- the bound is the branch's x
z-left l c = left-of (λ v → answer-to l (z-is v)) c

-- What the search returns after these answers. There is no supply in it.
expected : Said → (b t c fuel : Nat) → Outcome (Nat × Nat)
expected l b t c fuel = loops t (x-left l b) (y-left l) (z-left l c) fuel

private
  walk≡ : {A : Set} (f : Nat) (d : Draw) {K K′ : Nat → Nat → Outcome A} → ((v g : Nat) → K v g ≡ K′ v g) → walk-rest f d K ≡ walk-rest f d K′
  walk≡ f       (Draw.fixed v) h = h v f
  walk≡ zero    (Draw.ask v d) h = refl
  walk≡ (suc f) (Draw.ask v d) h = join≡ (h v f) (walk≡ f d h)
    where
    join≡ : {A : Set} {o o′ u u′ : Outcome A} → o ≡ o′ → u ≡ u′ → join o u ≡ join o′ u′
    join≡ refl refl = refl

loops≡ : (t fuel : Nat) {dx dx′ dz dz′ : Draw} {dy dy′ : Nat → Draw} → dx ≡ dx′ → ((x : Nat) → dy x ≡ dy′ x) → dz ≡ dz′ → loops t dx dy dz fuel ≡ loops t dx′ dy′ dz′ fuel
loops≡ t fuel {dx} refl h refl = walk≡ fuel dx λ x f → cong (λ d → walk-rest f d _) (h x)

-- The theorem: answers, their order and the status are the same at every supply.
mapped : (l : Said) (b t c fuel : Nat) (s : Supply) → search fuel (names-at s b c l) (tree-at s b t c) ≡ expected l b t c fuel
mapped l b t c fuel s = trans (searched s b t c fuel (names-at s b c l)) (loops≡ t fuel
  (rest-is-left b (x-at s) _ _ λ v i n → found s b c l (x-is v) i (the-name b (x-at s) v n))
  (λ x → rest-is-left x (y-at s) _ _ λ v i n → found s b c l (y-below-x (x - v)) i (cong just (sym (named-deep x (y-at s) v n))))
  (rest-is-left c (z-at s) _ _ λ v i n → found s b c l (z-is v) i (the-name c (z-at s) v n)))

any-two-supplies : (l : Said) (b t c fuel : Nat) (s s′ : Supply)
                 → search fuel (names-at s b c l) (tree-at s b t c) ≡ search fuel (names-at s′ b c l) (tree-at s′ b t c)
any-two-supplies l b t c fuel s s′ = trans (mapped l b t c fuel s) (sym (mapped l b t c fuel s′))
