{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38H, the view of a sound ledger is right (`ledger-true`). A ledger is sound in CA31D's sense, and all landed clients leave such a one: no high number
-- of a pair is too low, and no solved triple has too low a number. So a 0 in it means that nothing is shared.
module CA38H.FromLedger where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (choose)
open import CA13H.Language using (Val ; Var)
open import CA15C.Finite using (size)
open import CA27F.Exact using (Shows ; joint-exact ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family ; at)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Ledger ; Cell ; high ; thirds ; look)
open import CA36R.Right using (module For)
open import CA37G.OfBlocks using (shows? ; shows-is)
open import CA38G.OfBlocks using (shown-by)
open import CA38G.Labels using (same-number?)
open import CA38H.View
open import CA38H.ViewRight

private variable
  j m n : Nat
  X Y : Set

private
  just-same : {A : Set} {x y : A} → just x ≡ just y → x ≡ y
  just-same {x = x} e = cong (λ { (just z) → z ; nothing → x }) e

  place-less : (i : Var n) → suc (place-of i) ≤ n
  place-less {suc n} (inl _) = refl-≤ n
    where
    refl-≤ : (k : Nat) → k ≤ k
    refl-≤ zero    = tt
    refl-≤ (suc k) = refl-≤ k
  place-less {suc n} (inr i) = weaker (place-of i) n (place-less i)
    where
    weaker : (a b : Nat) → suc a ≤ b → a ≤ b
    weaker zero    b       l = tt
    weaker (suc a) (suc b) l = weaker a b l

  not-less : (k : Nat) → suc k ≤ k → ⊥
  not-less zero    ()
  not-less (suc k) l = not-less k l

  -- What is found at a place belongs to a member.
  from-place : (i : Nat) (xs : Family X n) (x : X) → at-place i xs ≡ just x → Σ (Var n) λ a → (place-of a ≡ i) × (at xs a ≡ x)
  from-place {n = zero}  i xs       x ()
  from-place {n = suc n} i (xs , y) x = by (equal i n) (equal-is i n)
    where
    by : (b : Bool) → (b ≡ true → i ≡ n) → choose b (just y) (at-place i xs) ≡ just x → Σ (Var (suc n)) λ a → (place-of a ≡ i) × (at (xs , y) a ≡ x)
    by true  p e = inl tt , (sym (p refl) , just-same e)
    by false p e = let a , (q , r) = from-place i xs x e in inr a , (q , r)

  at-each : (f : X → Y) (xs : Family X n) (i : Var n) → at (each f xs) i ≡ f (at xs i)
  at-each {n = suc n} f (xs , x) (inl _) = refl
  at-each {n = suc n} f (xs , x) (inr i) = at-each f xs i

-- The block with this place, in CA38G's words
shown-at : (as : Family (Block j) n) (a : Var n) (v : Val j) → shown-by as (place-of a) v ≡ shows? (at as a) v
shown-at {n = suc n} (as , b) (inl _) v with same-number? n n
... | inl _ = refl
... | inr h = ⊥-elim (h refl)
shown-at {n = suc n} (as , b) (inr a) v with same-number? (place-of a) n
... | inl e = ⊥-elim (not-less n (subst (λ k → suc k ≤ n) e (place-less a)))
... | inr _ = shown-at as a v

------------------------------------------------------------------------
-- 1. Where the zeros of a ledger come from

private
  choose-in : {A : Set} (b : Bool) {x : A} {xs ys : List A} {q : A} → q ∈ choose b (x ∷ xs) ys → ((b ≡ true) × (x ≡ q)) ⊎ ((q ∈ xs) ⊎ (q ∈ ys))
  choose-in true  (inl e) = inl (refl , e)
  choose-in true  (inr i) = inr (inl i)
  choose-in false i       = inr (inr i)

  zero-is : (k : Nat) → is-zero k ≡ true → k ≡ 0
  zero-is zero    e = refl
  zero-is (suc _) ()

  thirds-from : (b c : Nat) (ts : List (Var n × Nat)) (q : Blocks) → q ∈ zero-thirds b c ts → Σ (Var n) λ a → ((a , 0) ∈ ts) × (three (place-of a) b c ≡ q)
  thirds-from b c []             q ()
  thirds-from b c ((a , v) ∷ ts) q i with choose-in (is-zero v) {xs = zero-thirds b c ts} {ys = zero-thirds b c ts} i
  ... | inl (z , e) = a , (inl (cong (a ,_) (zero-is v z)) , e)
  ... | inr (inl k) = let x , (l , e) = thirds-from b c ts q k in x , (inr l , e)
  ... | inr (inr k) = let x , (l , e) = thirds-from b c ts q k in x , (inr l , e)

  row-from : (b : Nat) (row : Family (Cell n) m) (q : Blocks) → q ∈ row-zeros b row → Σ (Var n) λ a → Σ (Var m) λ c → ((a , 0) ∈ thirds (at row c)) × (three (place-of a) b (place-of c) ≡ q)
  row-from {m = zero}  b _        q ()
  row-from {m = suc m} b (cs , c) q i with ∈-++⁻ (zero-thirds b m (thirds c)) i
  ... | inl k = let a , (l , e) = thirds-from b m (thirds c) q k in a , (inl tt , (l , e))
  ... | inr k = let a , (d , (l , e)) = row-from b cs q k in a , (inr d , (l , e))

  all-from : (rows : Family (Family (Cell n) n) m) (q : Blocks) → q ∈ all-zeros rows →
             Σ (Var n) λ a → Σ (Var m) λ b → Σ (Var n) λ c → ((a , 0) ∈ thirds (at (at rows b) c)) × (three (place-of a) (place-of b) (place-of c) ≡ q)
  all-from {m = zero}      _            q ()
  all-from {n} {suc m} (rows , row) q i with ∈-++⁻ (row-zeros {n} {n} m row) i
  ... | inl k = let a , (c , (l , e)) = row-from m row q k in a , (inl tt , (c , (l , e)))
  ... | inr k = let a , (b , (c , (l , e))) = all-from rows q k in a , (inr b , (c , (l , e)))

------------------------------------------------------------------------
-- 2. A sound ledger

module _ (as : Family (Block j) n) where
  open For j using (module T)
  open Right (shown-by as)

  private
    no-more : (a : Nat) → a ≤ 0 → a ≡ 0
    no-more zero _ = refl

    shows-nothing : (a : Block j) → tuples a ≤ 0 → (v : Val j) → Shows a v → ⊥
    shows-nothing a z v s = none (shown a) (trans (tuples-right a (shown a) (fst (shown-lists a) , snd (shown-lists a))) (no-more _ z)) (snd (snd (shown-lists a) v) s)
      where
      none : (vs : List (Val j)) → size vs ≡ 0 → v ∈ vs → ⊥
      none []       e ()
      none (_ ∷ _) ()

    shows-it : (a : Var n) (v : Val j) → shown-by as (place-of a) v ≡ true → Shows (at as a) v
    shows-it a v e = fst (shows-is (at as a) v) (trans (sym (shown-at as a v)) e)

  ledger-true : (t : Ledger n) → T.Sound as t → True (from-ledger t)
  ledger-true t (right , above) = add-all-true (zero-triples t) (pairs-view t) triples pairs
    where
    triples : (q : Blocks) → q ∈ zero-triples t → Share-nothing q
    triples q i with all-from t q i
    ... | a , (b , (c , (l , refl))) = λ v p r s → shows-nothing (joint (joint (at as a) (at as b)) (at as c)) (low-enough (thirds (look t b c)) (above b c) l) v
        (snd (joint-exact (joint (at as a) (at as b)) (at as c) v) (snd (joint-exact (at as a) (at as b) v) (shows-it a v p , shows-it b v r) , shows-it c v s))
      where
      low-enough : (ts : List (Var n × Nat)) → T.Above as b c ts → (a , 0) ∈ ts → tuples (joint (joint (at as a) (at as b)) (at as c)) ≤ 0
      low-enough []             _       ()
      low-enough ((x , v) ∷ ts) (h , _) (inl e) = subst (λ p → T.Old.of-triple as (fst p) b c ≤ snd p) e h
      low-enough ((x , v) ∷ ts) (_ , h) (inr i) = low-enough ts h i
    pairs : True (pairs-view t)
    pairs = record { each-cell = λ x y c e → row x y c (at-place x (pairs-view t)) refl e }
      where
      to-view : Cell n → Nothing
      to-view c = nothing-in (is-zero (high c)) []
      row : (x y : Nat) (c : Nothing) (r : Maybe (Family Nothing n)) → at-place x (pairs-view t) ≡ r → row-cell y r ≡ just c → True-cell x y c
      row x y c nothing  p ()
      row x y c (just r) p e with from-place x (pairs-view t) r p
      ... | a , (refl , refl) with from-place y (at (pairs-view t) a) c e
      ...   | b , (refl , refl) = subst (True-cell (place-of a) (place-of b)) (sym is-cell)
          ((λ z v p q → shows-nothing (joint (at as a) (at as b)) (subst (tuples (joint (at as a) (at as b)) ≤_) (zero-is _ z) (fst (snd (right a b)))) v
            (snd (joint-exact (at as a) (at as b) v) (shows-it a v p , shows-it b v q))) , λ x ())
        where
        is-cell : at (at (pairs-view t) a) b ≡ to-view (look t a b)
        is-cell = trans (cong (λ r → at r b) (at-each (each to-view) t a)) (at-each to-view (at t a) b)
