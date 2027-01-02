{-# OPTIONS --safe --cubical-compatible #-}

-- Extend CA37D.Own's projection argument to the maximum over all six orders.
-- Local helpers for lookup, third and certain follow the private lemmas there.
module CA39L.Project where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Agda.Builtin.Nat using (_<_)
open import CA13D.Arithmetic using (choose ; smaller)
open import CA13H.Language using (Var)
open import CA15C.Finite using (size)
open import CA29D.Forest using (Family ; at)
open import CA30E.Grow using (each ; same)
open import CA30E.Orders using (at-each)
open import CA30R.Ledger using (low ; high ; thirds ; Ledger ; look ; larger ; found-third ; squeezed ; certain)
open import CA30R.Spend using (Question ; pair ; triple ; open-question)
open import CA31E.Resume using (is-third ; _or_ ; _and-not_ ; answered ; unasked)
open import CA36D.Regions using (as-family ; one-further ; place-in ; renamed ; inside ; cut ; part)
open import CA30E.Grow using (everyone)
open import CA30E.Orders using (at-everyone)
open import CA32P.Escape using (known)
open import CA33D.Classes using (is-zero)
open import CA34H.Cliques using (apart; names)
open import CA35D.Triples using (some-in)
open import CA35D.Right using (Picked; All-in)
open import CA37D.Own using (same-self; Distinct; unasked-same)
open import CA39L.Evidence
open import CA39L.Order using (Sym; regions-order)
private variable
  A : Set
  m n : Nat
private
  one-place : {i j : A} → just i ≡ just j → i ≡ j
  one-place {i = i} = cong (λ { nothing → i ; (just k) → k })
  same-eq : (a b : Var n) → same a b ≡ true → a ≡ b
  same-eq {suc n} (inl _) (inl _) e = refl
  same-eq {suc n} (inl _) (inr _) ()
  same-eq {suc n} (inr _) (inl _) ()
  same-eq {suc n} (inr a) (inr b) e = cong inr (same-eq a b e)
module _ (t : Ledger n) (ps : Family (Var n) m) (D : Distinct ps) where

  private
    -- Two places are the same exactly if their members are.
    alike : (i j : Var m) → same i j ≡ same (at ps i) (at ps j)
    alike i j = by (same i j) (same (at ps i) (at ps j)) refl refl
      where
      by : (b c : Bool) → same i j ≡ b → same (at ps i) (at ps j) ≡ c → b ≡ c
      by true  true  _ _ = refl
      by false false _ _ = refl
      by true  false e f = trans (sym (trans (cong (λ j → same (at ps i) (at ps j)) (sym (same-eq i j e))) (same-self (at ps i)))) f
      by false true  e f = trans (sym e) (trans (cong (same i) (sym (one-place (trans (sym (D i)) (trans (cong (place-in ps) (same-eq (at ps i) (at ps j) f)) (D j)))))) (same-self i))

    looked : (i j : Var m) → look (part t ps) i j ≡ cut t ps (look t (at ps i) (at ps j))
    looked i j = trans (cong (λ row → at row j) (at-each (λ a → each (λ b → cut t ps (look t a b)) ps) ps i)) (at-each (λ b → cut t ps (look t (at ps i) b)) ps j)

    -- A name that has no place, or that of its member
    Its : Var n → Maybe (Var m) → Set
    Its a nothing  = (i : Var m) → same (at ps i) a ≡ false
    Its a (just j) = at ps j ≡ a
  placed : (a : Var n) → Its a (place-in ps a)
  placed a = by (place-in ps a) refl
    where
    by : (o : Maybe (Var m)) → place-in ps a ≡ o → Its a o
    by nothing  e i = no (same (at ps i) a) refl
      where
      no : (b : Bool) → same (at ps i) a ≡ b → b ≡ false
      no false _ = refl
      no true  f = ⊥-elim (never (trans (sym (D i)) (trans (cong (place-in ps) (same-eq (at ps i) a f)) e)))
        where
        never : {i : Var m} → just i ≡ nothing → ⊥
        never ()
    by (just j) e = has ps a j e
      where
      has : {k : Nat} (qs : Family (Var n) k) (a : Var n) (j : Var k) → place-in qs a ≡ just j → at qs j ≡ a
      has {suc k} (qs , q) a j = on (same a q) refl (place-in qs a) (has qs a) j
        where
        on : (b : Bool) → same a q ≡ b → (o : Maybe (Var k)) → ((j : Var k) → o ≡ just j → at qs j ≡ a) → (j : Var (suc k)) → choose b (just (inl tt)) (one-further o) ≡ just j → at (qs , q) j ≡ a
        on true  e _        h j f = subst (λ j → at (qs , q) j ≡ a) (one-place f) (sym (same-eq a q e))
        on false e nothing  h j ()
        on false e (just i) h j f = subst (λ j → at (qs , q) j ≡ a) (one-place f) (h i refl)

  private
    found-inside : (i : Var m) (ts : List (Var n × Nat)) → found-third i (inside t ps ts) ≡ found-third (at ps i) ts
    found-inside i []             = refl
    found-inside i ((a , v) ∷ ts) = by (place-in ps a) (placed a)
      where
      by : (o : Maybe (Var m)) → Its a o → found-third i (renamed o v (inside t ps ts)) ≡ choose (same (at ps i) a) v (found-third (at ps i) ts)
      by nothing  h = trans (found-inside i ts) (sym (cong (λ b → choose b v (found-third (at ps i) ts)) (h i)))
      by (just j) h = trans (cong (λ b → choose b v (found-third i (inside t ps ts))) (trans (alike i j) (cong (same (at ps i)) h))) (cong (choose (same (at ps i) a) v) (found-inside i ts))

    low-same : (i j : Var m) → low (look (part t ps) i j) ≡ low (look t (at ps i) (at ps j))
    low-same i j = cong low (looked i j)

    high-same : (i j : Var m) → high (look (part t ps) i j) ≡ high (look t (at ps i) (at ps j))
    high-same i j = cong high (looked i j)

    both : {A B C : Set} (f : A → B → C) {a a′ : A} {b b′ : B} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
    both f refl refl = refl

    found-same : (i j k : Var m) → found-third i (thirds (look (part t ps) j k)) ≡ found-third (at ps i) (thirds (look t (at ps j) (at ps k)))
    found-same i j k = trans (cong (λ c → found-third i (thirds c)) (looked j k)) (found-inside i (thirds (look t (at ps j) (at ps k))))
  module _ (ns : Family Nat n) where
    private
      own = each (at ns) ps

      squeezed-same : (i j k : Var m) → squeezed own (part t ps) i j k ≡ squeezed ns t (at ps i) (at ps j) (at ps k)
      squeezed-same i j k = both _-_ (both _+_ (low-same i j) (low-same j k)) (at-each (at ns) ps j)
        where open import Agda.Builtin.Nat using (_-_)

      certain-same : (i j k : Var m) → certain own (part t ps) i j k ≡ certain ns t (at ps i) (at ps j) (at ps k)
      certain-same i j k = both larger (found-same i j k) (both larger (squeezed-same i j k) (both larger (squeezed-same j i k) (squeezed-same i k j)))

      v = at ps
      local = part t ps
      known-same : (a b c : Var m) → known own local (triple a b c) ≡ known ns t (triple (v a) (v b) (v c))
      known-same a b c = both larger (certain-same a b c)
        (both larger (found-same a b c) (both larger (found-same a c b)
          (both larger (found-same b a c) (both larger (found-same b c a)
            (both larger (found-same c a b) (found-same c b a))))))

      yes : (a b c : Var m) → some-in own local (triple a b c) ≡ true →
        some-in ns t (triple (v a) (v b) (v c)) ≡ true
      yes a b c e = trans (sym (both (λ u k → choose u false (choose (is-zero k) false true))
        (unasked-same t ps D ns (triple a b c)) (known-same a b c))) e

    lift : List (Var m) → List (Var n)
    lift [] = []
    lift (i ∷ is) = v i ∷ lift is

    picked : (xs ms : List (Var m)) → Picked xs ms → Picked (lift xs) (lift ms)
    picked [] ms p = tt
    picked (i ∷ is) (j ∷ ms) (inl (e , p)) = inl (cong v e , picked is ms p)
    picked (i ∷ is) (j ∷ ms) (inr p) = inr (picked (i ∷ is) ms p)

    adjacent : (xs : List (Var m)) → Clique local xs → Clique t (lift xs)
    adjacent [] c = tt
    adjacent (i ∷ is) (a , r) = near is a , adjacent is r
      where
      near : (js : List (Var m)) → All-in (λ j → apart local j i ≡ false) js →
        All-in (λ j → apart t j (v i) ≡ false) (lift js)
      near [] _ = tt
      near (j ∷ js) (h , u) = trans (sym (cong is-zero (high-same j i))) h , near js u

    clear : (xs : List (Var m)) → Clear ns t (lift xs) → Clear own local xs
    clear [] h = tt
    clear (i ∷ []) h = tt
    clear (i ∷ j ∷ []) h = trans (unasked-same t ps D ns (pair j i)) h
    clear (i ∷ j ∷ k ∷ []) h = trans (unasked-same t ps D ns (triple k j i)) h
    clear (i ∷ j ∷ k ∷ l ∷ []) h (a , b , c , d) =
      h (yes k j i a , yes l j i b , yes l k i c , yes l k j d)
    clear (_ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _) h = tt

    restrict-to : Ready ns t (names ps) → Exact own local
    restrict-to r = observe own local λ xs p c → clear xs
      (r (lift xs) (subst (Picked (lift xs)) whole (picked xs (names (everyone m)) p)) (adjacent xs c))
      where
      map : {A B : Set} → (A → B) → List A → List B
      map f [] = []
      map f (a ∷ as) = f a ∷ map f as
      tab : {k : Nat} (g : Var k → Var n) → (qs : Family (Var n) k) →
        ((i : Var k) → g i ≡ at qs i) → map g (names (everyone k)) ≡ names qs
      tab {zero} g qs h = refl
      tab {suc k} g (qs , q) h = both _∷_ (h (inl tt))
        (trans (through (everyone k)) (tab (λ i → g (inr i)) qs λ i → h (inr i)))
        where
        through : {j : Nat} (vs : Family (Var k) j) → map g (names (each inr vs)) ≡ map (λ i → g (inr i)) (names vs)
        through {zero} vs = refl
        through {suc j} (vs , a) = cong (g (inr a) ∷_) (through vs)
      same-map : (js : List (Var m)) → lift js ≡ map v js
      same-map [] = refl
      same-map (j ∷ js) = cong (v j ∷_) (same-map js)
      whole = trans (same-map (names (everyone m))) (tab v ps (λ i → refl))
