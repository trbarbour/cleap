{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33Q: decisions in the words of the source, and their translation into the names that a
-- search uses. A name depends on where the draw stands in the supply, on its upper bound and
-- on the number asked about. So the translation needs all three.
module CA33Q.Names where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Supplies using (Below; own; below-left; below-right; own-right)
open import Link.States using (decided-here; decided-other)
open import CA10F.Closed using (next)
open import CA31A.Stock using (Answer; yes; no)
open import CA33B.Draws using (Draw; fixed; ask; rest; restC)

------------------------------------------------------------------------
-- 1. In the words of the source: "is the number of short (or long) pieces v?", with an answer

data Piece : Set where
  short long : Piece

record Said : Set where
  constructor said
  field
    piece  : Piece
    number : Nat
    answer : Answer

private
  same-piece : (p q : Piece) → Dec (p ≡ q)
  same-piece short short = yes refl
  same-piece short long  = no λ ()
  same-piece long  short = no λ ()
  same-piece long  long  = yes refl

-- The runtime's `true` is the way that goes on, so it stands for a no.
as-bool : Answer → Bool
as-bool yes = false
as-bool no  = true

if-same : {A P Q : Set} → Dec P → Dec Q → A → A → A
if-same (yes _) (yes _) a b = a
if-same _       _       a b = b

-- What was said about a question. The first answer counts, as in the runtime.
answer-to : List Said → Piece → Nat → Maybe Bool
answer-to []                 p v = nothing
answer-to (said p′ v′ a ∷ l) p v = if-same (same-piece p p′) (v ≟ v′) (just (as-bool a)) (answer-to l p v)

-- What the answers leave of a draw up to m. There is no key and no supply in it.
left-of : (Nat → Maybe Bool) → Nat → Draw
left-of a zero    = fixed zero
left-of a (suc m) = by (a (suc m))
  where
  by : Maybe Bool → Draw
  by (just false) = fixed (suc m)
  by (just true)  = left-of a m
  by nothing      = ask (suc m) (left-of a m)

------------------------------------------------------------------------
-- 2. The name of the question "is it v?" in a draw up to m at the place s

name : Supply → Nat → Nat → Maybe ID
name s zero    v = nothing                               -- nobody asks "is it 0?"
name s (suc m) v = by (v ≟ suc m)
  where
  by : Dec (v ≡ suc m) → Maybe ID
  by (yes _) = just s
  by (no _)  = name (next s) m v

-- The same as a relation, which is easier to prove about
Named : Supply → Nat → Nat → ID → Set
Named s zero    v i = ⊥
Named s (suc m) v i = ((v ≡ suc m) × (i ≡ s)) ⊎ Named (next s) m v i

private
  below-next : (s : Supply) {i : ID} → Below (next s) i → Below s i
  below-next s b = below-right s (below-left (right s) b)

  not-next : (s : Supply) → Below (next s) s → ⊥
  not-next s b = own-right s (below-left (right s) b)

  too-large : (m : Nat) → suc m ≤ m → ⊥
  too-large (suc m) p = too-large m p

named-below : (m : Nat) (s : Supply) (v : Nat) {i : ID} → Named s m v i → Below s i
named-below (suc m) s v (inl (_ , refl)) = own s
named-below (suc m) s v (inr n)          = below-next s (named-below m (next s) v n)

named-small : (m : Nat) (s : Supply) (v : Nat) {i : ID} → Named s m v i → v ≤ m
named-small (suc m) s v (inl (refl , _)) = ≤-refl m
named-small (suc m) s v (inr n)          = ≤-suc v m (named-small m (next s) v n)

-- A name has one question, and a question one name.
one-question : (m : Nat) (s : Supply) (v w : Nat) {i : ID} → Named s m v i → Named s m w i → v ≡ w
one-question (suc m) s v w (inl (e , _))    (inl (e′ , _))   = trans e (sym e′)
one-question (suc m) s v w (inl (_ , refl)) (inr n)          = ⊥-elim (not-next s (named-below m (next s) w n))
one-question (suc m) s v w (inr n)          (inl (_ , refl)) = ⊥-elim (not-next s (named-below m (next s) v n))
one-question (suc m) s v w (inr n)          (inr n′)         = one-question m (next s) v w n n′

the-name : (m : Nat) (s : Supply) (v : Nat) {i : ID} → Named s m v i → name s m v ≡ just i
the-name (suc m) s v n with v ≟ suc m
the-name (suc m) s v (inl (_ , e))    | yes _ = cong just (sym e)
the-name (suc m) s v (inr n)          | yes e = ⊥-elim (too-large m (subst (_≤ m) e (named-small m (next s) v n)))
the-name (suc m) s v (inl (e , _))    | no d  = ⊥-elim (d e)
the-name (suc m) s v (inr n)          | no d  = the-name m (next s) v n

is-named : (m : Nat) (s : Supply) (v : Nat) (i : ID) → name s m v ≡ just i → Named s m v i
is-named (suc m) s v i e with v ≟ suc m
is-named (suc m) s v i  e    | yes d = inl (d , cong (or s) (sym e))
  where
  or : ID → Maybe ID → ID
  or j (just i) = i
  or j nothing  = j
is-named (suc m) s v i  e    | no d  = inr (is-named m (next s) v i e)

------------------------------------------------------------------------
-- 3. Two draws at places that share no name, and the translation of a list of answers. An
-- answer to a question that nobody asks has no name and is left out.

module _ (d e : Supply) (apart : (i : ID) → Below d i → Below e i → ⊥) (b c : Nat) where

  place : Piece → Supply
  place short = d
  place long  = e

  bound : Piece → Nat
  bound short = b
  bound long  = c

  with-name : Maybe ID → Answer → Decisions → Decisions
  with-name nothing  a δ = δ
  with-name (just i) a δ = (i , as-bool a) ∷ δ

  in-names : List Said → Decisions
  in-names []               = []
  in-names (said p v a ∷ l) = with-name (name (place p) (bound p) v) a (in-names l)

  private
    one-piece : (p q : Piece) (v w : Nat) {i : ID} → Named (place p) (bound p) v i → Named (place q) (bound q) w i → p ≡ q
    one-piece short short v w n m = refl
    one-piece long  long  v w n m = refl
    one-piece short long  v w n m = ⊥-elim (apart _ (named-below b d v n) (named-below c e w m))
    one-piece long  short v w n m = ⊥-elim (apart _ (named-below b d w m) (named-below c e v n))

  -- The runtime finds under the name what was said about the question.
  found : (l : List Said) (p : Piece) (v : Nat) (i : ID) → Named (place p) (bound p) v i → decided i (in-names l) ≡ answer-to l p v
  found []                 p v i n = refl
  found (said q w a ∷ l) p v i n with same-piece p q | v ≟ w
  ... | yes refl | yes refl = subst (λ m → decided i (with-name m a (in-names l)) ≡ just (as-bool a)) (sym (the-name (bound p) (place p) v n)) (decided-here i (as-bool a) (in-names l))
  ... | yes refl | no differ = other (λ m → differ (one-question (bound p) (place p) v w n m)) (found l p v i n)
    where
    other : (Named (place p) (bound p) w i → ⊥) → decided i (in-names l) ≡ answer-to l p v → decided i (in-names (said p w a ∷ l)) ≡ answer-to l p v
    other no-name h with name (place p) (bound p) w | is-named (bound p) (place p) w i
    ... | nothing | _ = h
    ... | just j  | t = trans (decided-other i j (as-bool a) (in-names l) λ { refl → no-name (t refl) }) h
  ... | no differ | _ = other (λ m → differ (one-piece p q v w n m)) (found l p v i n)
    where
    other : (Named (place q) (bound q) w i → ⊥) → decided i (in-names l) ≡ answer-to l p v → decided i (in-names (said q w a ∷ l)) ≡ answer-to l p v
    other no-name h with name (place q) (bound q) w | is-named (bound q) (place q) w i
    ... | nothing | _ = h
    ... | just j  | t = trans (decided-other i j (as-bool a) (in-names l) λ { refl → no-name (t refl) }) h

------------------------------------------------------------------------
-- 4. So CA33B's rest of a draw is what the answers leave of it.

rest-is-left : (m : Nat) (s : Supply) (δ : Decisions) (a : Nat → Maybe Bool) → ((v : Nat) (i : ID) → Named s m v i → decided i δ ≡ a v) → rest δ s m ≡ left-of a m
rest-is-left zero    s δ a h = refl
rest-is-left (suc m) s δ a h = subst (λ d → restC d δ s m ≡ left-of a (suc m)) (sym (h (suc m) s (inl (refl , refl)))) step
  where
  below : rest δ (next s) m ≡ left-of a m
  below = rest-is-left m (next s) δ a λ v i n → h v i (inr n)
  step : restC (a (suc m)) δ s m ≡ left-of a (suc m)
  step with a (suc m)
  ... | just false = refl
  ... | just true  = below
  ... | nothing    = cong (ask (suc m)) below
