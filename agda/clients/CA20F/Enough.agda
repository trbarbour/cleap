{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20F: the sum's keys are enough for the hints. Justified they are with any list of
-- keys (CA18B), because a bit whose key isn't in the list is left out. Here nothing is
-- left out: what the solver is told, read back as keys and bits, is what was computed. So
-- it is told the same as with the keys of all draws.
module CA20F.Enough where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (ID; sameID)
open import Kics.Types
open import Link.Read using (Envᴸ; valueᴸ)
open import Meaning.Demand using (Ctx; ∅; _▸_; Var; here; there; nat; _⊗_)
open import CA13H.Language renaming (Var to Unknown)
open import CA15E.Assignments using (key-itself)
open import CA15E.Sound using (Each; each-++)
open import CA18B.Numbers
open import CA18B.Hints
open import CA18B.Justified using (Known-key; Coveredᴺ; Coveredᴱ; covered-value; covered-more; own-keys; known-first; known-second; unknown-right)
open import CA19F.Program using (Point; distinct; keysᴱ; keys-of)
open import CA19F.Right using (known-distinct; environment-covered)
open import CA20F.Support

private variable
  Γ : Ctx

------------------------------------------------------------------------
-- 1. The list has every key of every number in the sum.

private
  at-place : (Δ : Ctx) → Envᴸ Δ → Nat → Natᴸ
  at-place ∅             δ       k       = failᴺ
  at-place (Δ ▸ nat)     (δ , a) zero    = a
  at-place (Δ ▸ (_ ⊗ _)) (δ , a) zero    = failᴺ
  at-place (Δ ▸ _)       (δ , a) (suc k) = at-place Δ δ k

  value-at : {Δ : Ctx} (x : Var Δ nat) (δ : Envᴸ Δ) → valueᴸ x δ ≡ at-place Δ δ (position x)
  value-at here                δ       = refl
  value-at (there {σ = nat}   x) (δ , _) = value-at x δ
  value-at (there {σ = _ ⊗ _} x) (δ , _) = value-at x δ

  equal-right : (a b : Nat) → equal a b ≡ true → a ≡ b
  equal-right zero    zero    p = refl
  equal-right (suc a) (suc b) p = cong suc (equal-right a b p)

  same-value : (γ : Envᴸ Γ) (x y : Var Γ nat) → same x y ≡ true → valueᴸ y γ ≡ valueᴸ x γ
  same-value {Γ} γ x y p = trans (value-at y γ) (trans (cong (at-place Γ γ) (sym (equal-right _ _ p))) (sym (value-at x γ)))

module _ (ks : List ID) (γ : Envᴸ Γ) where

  InItem : Item Γ → Set
  InItem unit   = ⊤
  InItem (at x) = Coveredᴺ ks (valueᴸ x γ)

  More : Nat → Set
  More zero    = ⊥
  More (suc _) = ⊤

  -- A variable that comes again later has its keys there.
  comes-again : (x : Var Γ nat) (us : List (Item Γ)) → More (count γ x us) → Each InItem us → Coveredᴺ ks (valueᴸ x γ)
  comes-again x []          () h
  comes-again x (unit ∷ us) e (_ , h) = comes-again x us e h
  comes-again x (at y ∷ us) e (c , h) = by (same x y) (same-value γ x y) e
    where
    by : (b : Bool) → (b ≡ true → valueᴸ y γ ≡ valueᴸ x γ) → More (one-more b (count γ x us)) → Coveredᴺ ks (valueᴸ x γ)
    by true  s _ = subst (Coveredᴺ ks) (s refl) c
    by false _ e = comes-again x us e h

  all-read : (us : List (Item Γ)) → ((i : ID) → Known-key (read γ us) i → Known-key ks i) → Each InItem us
  all-read []          f = tt
  all-read (unit ∷ us) f = tt , all-read us f
  all-read (at x ∷ us) f = by (count γ x us) refl f
    where
    v = valueᴸ x γ
    by : (c : Nat) → count γ x us ≡ c → ((i : ID) → Known-key (read-at γ c (keysᴺ v) (read γ us)) i → Known-key ks i) → Each InItem (at x ∷ us)
    by zero    e f = covered-more (keysᴺ v) ks (λ i k → f i (known-first (keysᴺ v) (read γ us) i k)) v (own-keys v)
                   , all-read us (λ i k → f i (known-second (keysᴺ v) (read γ us) i k))
    by (suc _) e f = let h = all-read us f in comes-again x us (subst More (sym e) tt) h , h

support-reads : (P : Point) → Each (InItem (support P) (Point.numbers P)) (items (Point.sum P))
support-reads P = all-read (support P) (Point.numbers P) (items (Point.sum P)) (known-distinct (read (Point.numbers P) (items (Point.sum P))))

------------------------------------------------------------------------
-- 2. So it has the key of every bit that is computed.

module _ (ks : List ID) where

  KnownBit : ID × Bool → Set
  KnownBit (i , _) = Known-key ks i

  KnownBits : Bits → Set
  KnownBits nothing   = ⊤
  KnownBits (just bs) = Each KnownBit bs

  needed-known : (ok : Nat → Bool) (a : Natᴸ) → Coveredᴺ ks a → KnownBits (needed ok a)
  needed-known ok zeroᴸ    c = by (ok 0)
    where
    by : (b : Bool) → KnownBits (when-true b)
    by true  = tt
    by false = tt
  needed-known ok (sucᴸ a) c = needed-known (λ v → ok (suc v)) a c
  needed-known ok (choiceᴺ i l r) (k , cl , cr) = by (needed ok l) (needed ok r) (needed-known ok l cl) (needed-known ok r cr)
    where
    by : (bs cs : Bits) → KnownBits bs → KnownBits cs → KnownBits (turn i bs cs)
    by nothing  nothing  _ _ = tt
    by nothing  (just _) _ h = k , h
    by (just _) nothing  h _ = k , h
    by (just _) (just _) _ _ = tt
  needed-known ok failᴺ    c = tt

  module _ (γ : Envᴸ Γ) where

    collect-known : (r : Nat) (us js : List (Item Γ)) → Each (InItem ks γ) js → KnownBits (collect γ r us js)
    collect-known r us []          h       = tt
    collect-known r us (unit ∷ js) (_ , h) = collect-known r us js h
    collect-known r us (at x ∷ js) (c , h) = by (count γ x js) (needed-known _ (valueᴸ x γ) c) (collect-known r us js h)
      where
      both-known : (bs cs : Bits) → KnownBits bs → KnownBits cs → KnownBits (all-of bs cs)
      both-known (just bs) (just _) p q = each-++ bs p q
      both-known (just _)  nothing  p q = tt
      both-known nothing   _        p q = tt
      by : (c : Nat) {bs cs : Bits} → KnownBits bs → KnownBits cs → KnownBits (collect-at γ c bs cs)
      by zero    {bs} {cs} p q = both-known bs cs p q
      by (suc _)           p q = q

    bits-known : (o : Left) (us : List (Item Γ)) → Each (InItem ks γ) us → KnownBits (bits γ o us)
    bits-known nothing  us h = tt
    bits-known (just r) us h = collect-known r us us h

------------------------------------------------------------------------
-- 3. What the solver is told, read back

-- `cs` binds exactly these keys to these bits, in this order.
Tells : (ks : List ID) → Problem (size ks) → List (ID × Bool) → Set
Tells ks []              []             = ⊤
Tells ks ((x is b) ∷ cs) ((i , c) ∷ bs) = ((key ks x ≡ i) × (b ≡ c)) × Tells ks cs bs
Tells ks _               _              = ⊥

finds : (ks : List ID) (i : ID) → Known-key ks i → Σ (Unknown (size ks)) λ x → unknown-of ks i ≡ just x
finds (j ∷ ks) i k = by (sameID j i) refl k
  where
  not-both : {b : Bool} → b ≡ true → b ≡ false → ⊥
  not-both refl ()
  by : (b : Bool) → sameID j i ≡ b → Known-key (j ∷ ks) i → Σ (Unknown (size (j ∷ ks))) λ x → among j ks b (unknown-of ks i) ≡ just x
  by true  _ _           = inl tt , refl
  by false n (inl _ , p) = ⊥-elim (not-both (subst (λ i → sameID j i ≡ true) p (key-itself j)) n)
  by false n (inr x , p) = let y , q = finds ks i (x , p) in inr y , cong (among j ks false) q

atoms-tell : (ks : List ID) (bs : List (ID × Bool)) → Each (KnownBit ks) bs → Tells ks (atoms ks bs) bs
atoms-tell ks []             _       = tt
atoms-tell ks ((i , b) ∷ bs) (k , h) = let x , e = finds ks i k in
  subst (λ m → Tells ks (atom m b (atoms ks bs)) ((i , b) ∷ bs)) (sym e) ((unknown-right ks i x e , refl) , atoms-tell ks bs h)

private
  later : {B : Set} {Q : B → Set} (js : List B) {us : List B} → Each Q (js ++ us) → Each Q us
  later []       h       = h
  later (_ ∷ js) (_ , h) = later js h

-- A list with all keys of the sum's numbers loses no bit, wherever in the sum the hint is
-- and whatever is left to pay.
nothing-left-out : (ks : List ID) (γ : Envᴸ Γ) (js us : List (Item Γ)) → Each (InItem ks γ) (js ++ us)
                 → (o : Left) (bs : List (ID × Bool)) → bits γ o us ≡ just bs → Tells ks (announce ks (bits γ o us)) bs
nothing-left-out ks γ js us h o bs e = subst (λ b → Tells ks (announce ks b) bs) (sym e)
  (atoms-tell ks bs (subst (KnownBits ks) e (bits-known ks γ o us (later js h))))

all-covered : (P : Point) → Coveredᴱ (keys-of P) (Point.scope P) (Point.numbers P)
all-covered P = environment-covered (Point.scope P) (Point.numbers P) (keys-of P) (known-distinct (keysᴱ (Point.scope P) (Point.numbers P)))

module _ (P : Point) where

  private
    γ = Point.numbers P
    of-the-sum = items (Point.sum P)

  -- With the sum's keys, and with those of all draws: the same bits
  support-tells : (js us : List (Item (Point.scope P))) → js ++ us ≡ of-the-sum → (o : Left) (bs : List (ID × Bool)) → bits γ o us ≡ just bs
                → Tells (support P) (announce (support P) (bits γ o us)) bs
  support-tells js us e = nothing-left-out (support P) γ js us (subst (Each (InItem (support P) γ)) (sym e) (support-reads P))

  all-tell : (js us : List (Item (Point.scope P))) → js ++ us ≡ of-the-sum → (o : Left) (bs : List (ID × Bool)) → bits γ o us ≡ just bs
           → Tells (keys-of P) (announce (keys-of P) (bits γ o us)) bs
  all-tell js us e = nothing-left-out (keys-of P) γ js us (each-in (js ++ us))
    where
    each-in : (us : List (Item (Point.scope P))) → Each (InItem (keys-of P) γ) us
    each-in []          = tt
    each-in (unit ∷ us) = tt , each-in us
    each-in (at x ∷ us) = covered-value (keys-of P) γ (all-covered P) x , each-in us
