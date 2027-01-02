{-# OPTIONS --safe --cubical-compatible #-}

-- What a successful read says on every ordered clique, and conversely.
module CA39L.Evidence where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import CA13D.Arithmetic using (choose)
open import CA13H.Language using (Var)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (everyone)
open import CA30R.Ledger using (Ledger)
open import CA30R.Spend using (Question; pair; triple)
open import CA31E.Resume using (unasked)
open import CA33D.Classes using (Reading; reading; missing; read; one-more-read; all-singles)
open import CA34H.Cliques using (names; groups; apart; ends; near; fours-in)
import CA34H.Right as Old
open import CA35D.Triples
open import CA35D.Right using (Picked; All-in; into-below; into-ends; triple-read; EachThree; named-if; only-if; fewer-named)

private variable
  A B : Set
  n d : Nat

Clique : Ledger n → List (Var n) → Set
Clique t [] = ⊤
Clique t (i ∷ is) = All-in (λ j → apart t j i ≡ false) is × Clique t is

private
  either : (xs ys : List A) {x : A} → x ∈ (xs ++ ys) → (x ∈ xs) ⊎ (x ∈ ys)
  either [] ys p = inr p
  either (a ∷ xs) ys (inl e) = inl (inl e)
  either (a ∷ xs) ys (inr p) with either xs ys p
  ... | inl q = inl (inr q)
  ... | inr q = inr q

  single : {a : A} (ms : List A) → a ∈ ms → Picked (a ∷ []) ms
  single (b ∷ ms) (inl e) = inl (e , tt)
  single (b ∷ ms) (inr p) = inr (single ms p)

  module _ (t : Ledger n) where
    back : (i : Var n) (xs ms : List (Var n)) → Picked xs (near t i ms) →
      Picked xs ms × All-in (λ k → apart t k i ≡ false) xs
    back i [] ms p = tt , tt
    back i (x ∷ xs) (m ∷ ms) p = by (apart t m i) refl p
      where
      by : (b : Bool) → apart t m i ≡ b →
        Picked (x ∷ xs) (choose b (near t i ms) (m ∷ near t i ms)) →
        Picked (x ∷ xs) (m ∷ ms) × All-in (λ k → apart t k i ≡ false) (x ∷ xs)
      by true e q = let a , r = back i (x ∷ xs) ms q in inr a , r
      by false e (inl (refl , q)) = let a , r = back i xs ms q in inl (refl , a) , e , r
      by false e (inr q) = let a , r = back i (x ∷ xs) ms q in inr a , r

    descend : (f : Var n → Groups d (Var n) → List B) (ms : List (Var n)) (b : B) →
      b ∈ below f (groups t (suc d) ms) →
      Σ (Var n) λ i → Σ (List (Var n)) λ ks →
      ((xs : List (Var n)) → Picked xs ks → Picked (i ∷ xs) ms × All-in (λ k → apart t k i ≡ false) xs)
        × (b ∈ f i (groups t d ks))
    descend {d = d} f (i ∷ ms) b p with either (f i (groups t d (near t i ms))) (below f (groups t (suc d) ms)) p
    ... | inl q = i , near t i ms , (λ xs h → let a , r = back i xs ms h in inl (refl , a) , r) , q
    ... | inr q = let j , ks , k , y = descend f ms b q
                  in j , ks , (λ xs h → let a , r = k xs h in inr a , r) , y

module _ (ns : Family Nat n) (t : Ledger n) where
  Clear : List (Var n) → Set
  Clear (i ∷ j ∷ []) = unasked ns t (pair j i) ≡ false
  Clear (i ∷ j ∷ k ∷ []) = unasked ns t (triple k j i) ≡ false
  Clear (i ∷ j ∷ k ∷ m ∷ []) = EachThree t ns m k j i → ⊥
  Clear _ = ⊤

  Ready : List (Var n) → Set
  Ready ms = (xs : List (Var n)) → Picked xs ms → Clique t xs → Clear xs

  Exact : Set
  Exact = Σ Nat λ u → verdict ns t ≡ number-is u

  private
    Closed : List (Question n) → Set
    Closed qs = (q : Question n) → q ∈ qs → unasked ns t q ≡ false

    closed : (qs : List (Question n)) → missing (read ns t qs) ≡ [] → Closed qs
    closed [] h r ()
    closed (q ∷ qs) h = by (unasked ns t q) (read ns t qs) refl refl h
      where
      by : (b : Bool) (r : Reading _) → unasked ns t q ≡ b → read ns t qs ≡ r →
        missing (one-more-read ns t q r b) ≡ [] → Closed (q ∷ qs)
      by true (reading v rs) e y ()
      by false (reading v rs) e y z r (inl i) = trans (cong (unasked ns t) (sym i)) e
      by false (reading v rs) e y z r (inr i) = closed qs (trans (cong missing y) z) r i

    no-missing : (qs : List (Question n)) → Closed qs → missing (read ns t qs) ≡ []
    no-missing [] h = refl
    no-missing (q ∷ qs) h rewrite h q (inl refl) = go (read ns t qs) (no-missing qs (λ r i → h r (inr i)))
      where
      go : (r : Reading _) → missing r ≡ [] → missing (one-more-read ns t q r false) ≡ []
      go (reading v rs) e = e

    g = all-groups t
    ms = names (everyone n)
    ps = pairs-in g
    ts = triples-in g

    record Complete : Set where
      constructor ok
      field
        none : uncovered-in ns t g ≡ []
        two : Closed ps
        three : Closed ts

    complete : Exact → Complete
    complete (u , e) = by (uncovered-in ns t g) (read ns t ps) (read ns t ts) refl refl refl e
      where
      by : (fs : List (Four n)) (p r : Reading n) → uncovered-in ns t g ≡ fs →
        read ns t ps ≡ p → read ns t ts ≡ r → decided (all-singles ns) fs p r ≡ number-is u → Complete
      by (_ ∷ _) p r h i j ()
      by [] (reading a (_ ∷ _)) (reading b rs) h i j ()
      by [] (reading a []) (reading b (_ ∷ _)) h i j ()
      by [] (reading a []) (reading b []) h i j _ =
        ok h (closed ps (cong missing i)) (closed ts (cong missing j))

    result : Complete → Exact
    result (ok h i j) = by (uncovered-in ns t g) (read ns t ps) (read ns t ts) h (no-missing ps i) (no-missing ts j)
      where
      by : (fs : List (Four n)) (p r : Reading n) → fs ≡ [] → missing p ≡ [] → missing r ≡ [] →
        Σ Nat λ u → decided (all-singles ns) fs p r ≡ number-is u
      by (_ ∷ _) p r ()
      by [] (reading a (_ ∷ _)) r h ()
      by [] (reading a []) (reading b (_ ∷ _)) h i ()
      by [] (reading a []) (reading b []) _ _ _ = _ , refl

  restrict : Exact → Ready ms
  restrict w = go
    where
    open Complete (complete w)
    go : Ready ms
    go [] p c = tt
    go (i ∷ []) p c = tt
    go (i ∷ j ∷ []) p ((ji , _) , _) = two (pair j i)
      (into-below t _ i (j ∷ []) ms (ji , tt) (λ ks → into-ends t {d = 2} (λ j → pair j i) ks j) p)
    go (i ∷ j ∷ k ∷ []) p ((ji , ki , _) , (kj , _) , _) = three (triple k j i)
      (triple-read t i j k ms (ji , ki) kj p)
    go (i ∷ j ∷ k ∷ m ∷ []) p ((ji , ki , mi , _) , (kj , mj , _) , (mk , _) , _) all =
      subst (four m k j i ∈_) none (named-if t ns i j k m ms (ji , ki , mi) (kj , mj) mk all p)
    go (_ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _) p c = tt

  observe : Ready ms → Exact
  observe r = result (ok none two three)
    where
    impossible : (f : Four _) → f ∈ uncovered-in ns t g → ⊥
    impossible f@(four m k j i) p =
      let q , a = only-if t ns ms f p
          (mk , mj , mi) , kj , ki , ji = Old.fours-right t ms f (fewer-named ns t g f p)
      in r (i ∷ j ∷ k ∷ m ∷ []) q ((ji , ki , mi , tt) , (kj , mj , tt) , (mk , tt) , tt , tt) a
    empty : (fs : List (Four _)) → ((f : Four _) → f ∈ fs → ⊥) → fs ≡ []
    empty [] h = refl
    empty (f ∷ fs) h = ⊥-elim (h f (inl refl))
    none = empty (uncovered-in ns t g) impossible
    two : Closed ps
    two q p =
      let i , ks , hi , w = descend t {d = 3} (λ i → ends (λ j → pair j i)) ms q p
          j , h , e = Old.from-ends t {d = 2} (λ j → pair j i) ks q w
          picked , u = hi (j ∷ []) (single ks h)
      in subst (λ a → unasked ns t a ≡ false) e (r (i ∷ j ∷ []) picked (u , tt , tt))
    three : Closed ts
    three q p =
      let i , js , hi , w = descend t {d = 3} (λ i → below λ j → ends (λ k → triple k j i)) ms q p
          j , ks , hj , v = descend t {d = 2} (λ j → ends (λ k → triple k j i)) js q w
          k , h , e = Old.from-ends t {d = 1} (λ k → triple k j i) ks q v
          a , u = hj (k ∷ []) (single ks h)
          picked , z = hi (j ∷ k ∷ []) a
      in subst (λ a → unasked ns t a ≡ false) e (r (i ∷ j ∷ k ∷ []) picked (z , u , tt , tt))
