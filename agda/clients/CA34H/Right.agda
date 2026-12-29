{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34H, the theorems, for members that each show finitely many things, and then for CA27F's blocks.
--
-- * If the verdict for a sound ledger is a number, it is that of the union. Nothing is claimed by the caller.
-- * If it names four members, no two of them are apart by the ledger.
-- * If there are no such four, and the ledger has an answer to each question that is needed, the verdict is a number.
-- * So the limits stay safe if the verdict replaces them, for CA32R's client after any parts too.

module CA34H.Right where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Bag using (Discrete ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA13D.Arithmetic using (choose ; +-zero ; +-comm ; +-assoc)
open import CA13H.Language using (Val ; Var ; _⇔_)
open import CA15C.Finite using (size ; val-discrete)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA28P.Lists using (Listing)
open import CA29D.Exact using () renaming (module General to Pairs)
open import CA29D.Forest using (Family ; at ; module Sums)
import CA29D.OfBlocks as D
open import CA30E.Grow using (each ; everyone)
open import CA30E.Orders using (at-each ; at-everyone)
open import CA30R.Ledger
open import CA30R.Spend using (Question ; pair ; triple)
open import CA31D.Right using () renaming (module Tight to Two)
open import CA31F.Right using (module Kept)
open import CA31P.Hints using (Hints)
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA32E.Apart using (Way)
open import CA32E.Right using (AllHave ; zeros ; zeros-empty)
open import CA32P.Escape using (answer)
open import CA32P.Four using () renaming (module General to Numbers)
open import CA32P.Right using (module Finish)
open import CA32R.Combined
open import CA32R.Right using (union-around)
open import CA33D.Classes using (is-zero ; Reading ; reading ; amount ; missing ; read ; all-singles)
open import CA33D.Fourth renaming (module General to Fourth)
open import CA33D.Right using (total ; module Decides ; known-after)
open import CA34H.Cliques

private variable
  A B : Set
  d m n : Nat

private
  no-more : (a : Nat) → a ≤ 0 → a ≡ 0
  no-more zero    _ = refl
  no-more (suc a) ()

  is-none : (a : Nat) → is-zero a ≡ true → a ≡ 0
  is-none zero    _ = refl
  is-none (suc a) ()

  both : {a b c e : Nat} → a ≡ b → c ≡ e → a + c ≡ b + e
  both refl refl = refl

  nil-++ : (xs ys : List A) → xs ++ ys ≡ [] → (xs ≡ []) × (ys ≡ [])
  nil-++ []       ys e = refl , e
  nil-++ (x ∷ xs) ys ()

  taken-back : (u m k : Nat) → u + m ≡ k → (k - m) ≡ u
  taken-back u zero    k       e = trans (sym e) (+-zero u)
  taken-back u (suc m) zero    e = ⊥-elim (no-suc (trans (sym (+-comm u (suc m))) e))
    where
    no-suc : {a : Nat} → suc a ≡ 0 → ⊥
    no-suc ()
  taken-back u (suc m) (suc k) e = taken-back u m k (down (trans (sym (trans (+-comm u (suc m)) (cong suc (+-comm m u)))) e))
    where
    down : {a b : Nat} → suc a ≡ suc b → a ≡ b
    down = cong λ { zero → zero ; (suc a) → a }

  same-family : (xs ys : Family A n) → ((i : Var n) → at xs i ≡ at ys i) → xs ≡ ys
  same-family {n = zero}  _        _        h = refl
  same-family {n = suc n} (xs , x) (ys , y) h = pairwise (same-family xs ys (λ i → h (inr i))) (h (inl tt))
    where
    pairwise : {xs ys : Family _ n} {x y : _} → xs ≡ ys → x ≡ y → (xs , x) ≡ (ys , y)
    pairwise refl refl = refl

  total-++ : (f : Question n → Nat) (qs rs : List (Question n)) → total f (qs ++ rs) ≡ total f rs + total f qs
  total-++ f []       rs = sym (+-zero (total f rs))
  total-++ f (q ∷ qs) rs = trans (cong (_+ f q) (total-++ f qs rs)) (+-assoc (total f rs) (total f qs) (f q))

------------------------------------------------------------------------
-- 1. Sums over all members, all pairs and all triples of a list. What is 0 may be left out.

sum-over : List A → (A → Nat) → Nat
sum-over []       f = 0
sum-over (a ∷ as) f = sum-over as f + f a

pair-sum : List A → (A → A → Nat) → Nat
pair-sum []       f = 0
pair-sum (i ∷ ms) f = pair-sum ms f + sum-over ms (λ m → f m i)

triple-sum : List A → (A → A → A → Nat) → Nat
triple-sum []       f = 0
triple-sum (i ∷ ms) f = triple-sum ms f + pair-sum ms (λ k j → f k j i)

module _ (t : Ledger n) where

  private
    all-zero : (ms : List (Var n)) (f : Var n → Nat) → ((m : Var n) → f m ≡ 0) → sum-over ms f ≡ 0
    all-zero []       f h = refl
    all-zero (m ∷ ms) f h = trans (both (all-zero ms f h) (h m)) refl

    choice : {P : List (Var n) → Set} (b : Bool) {x y : List (Var n)} → (b ≡ true → P x) → (b ≡ false → P y) → P (choose b x y)
    choice true  f g = f refl
    choice false f g = g refl

    near-sum : (i : Var n) (ms : List (Var n)) (f : Var n → Nat) → ((m : Var n) → apart t m i ≡ true → f m ≡ 0) → sum-over (near t i ms) f ≡ sum-over ms f
    near-sum i []       f h = refl
    near-sum i (m ∷ ms) f h = choice {P = λ ks → sum-over ks f ≡ sum-over ms f + f m} (apart t m i)
      (λ z → trans (near-sum i ms f h) (sym (trans (cong (sum-over ms f +_) (h m z)) (+-zero _))))
      λ _ → cong (_+ f m) (near-sum i ms f h)

    near-pairs : (i : Var n) (ms : List (Var n)) (f : Var n → Var n → Nat) → ((k j : Var n) → apart t k i ≡ true → f k j ≡ 0) → ((k j : Var n) → apart t j i ≡ true → f k j ≡ 0) →
                 pair-sum (near t i ms) f ≡ pair-sum ms f
    near-pairs i []       f h g = refl
    near-pairs i (j ∷ ms) f h g = choice {P = λ ks → pair-sum ks f ≡ pair-sum ms f + sum-over ms (λ k → f k j)} (apart t j i)
      (λ z → trans (near-pairs i ms f h g) (sym (trans (cong (pair-sum ms f +_) (all-zero ms (λ k → f k j) (λ k → g k j z))) (+-zero _))))
      λ _ → both (near-pairs i ms f h g) (near-sum i ms (λ k → f k j) (λ k → h k j))

    ends-total : (f : Question n → Nat) (q : Var n → Question n) (ms : List (Var n)) → total f (ends q (groups t (suc d) ms)) ≡ sum-over ms (λ m → f (q m))
    ends-total         f q []       = refl
    ends-total {d = d} f q (m ∷ ms) = cong (_+ f (q m)) (ends-total {d = d} f q ms)

  two-total : (f : Question n → Nat) (q : Var n → Var n → Question n) → ((m i : Var n) → apart t m i ≡ true → f (q m i) ≡ 0) →
              (ms : List (Var n)) → total f (below (λ i → ends (λ m → q m i)) (groups t (suc (suc d)) ms)) ≡ pair-sum ms (λ m i → f (q m i))
  two-total         f q h []       = refl
  two-total {d = d} f q h (i ∷ ms) = trans (total-++ f (ends (λ m → q m i) (groups t (suc d) (near t i ms))) (below (λ i → ends (λ m → q m i)) (groups t (suc (suc d)) ms)))
    (both (two-total {d = d} f q h ms) (trans (ends-total {d = d} f (λ m → q m i) (near t i ms)) (near-sum i ms (λ m → f (q m i)) (λ m → h m i))))

  three-total : (f : Question n → Nat) (q : Var n → Var n → Var n → Question n) → ((k j i : Var n) → (apart t k j ≡ true) ⊎ ((apart t k i ≡ true) ⊎ (apart t j i ≡ true)) → f (q k j i) ≡ 0) →
                (ms : List (Var n)) → total f (below (λ i → below (λ j → ends (λ k → q k j i))) (groups t (suc (suc (suc d))) ms)) ≡ triple-sum ms (λ k j i → f (q k j i))
  three-total         f q h []       = refl
  three-total {d = d} f q h (i ∷ ms) = trans (total-++ f (below (λ j → ends (λ k → q k j i)) (groups t (suc (suc d)) (near t i ms))) (below (λ i → below (λ j → ends (λ k → q k j i))) (groups t (suc (suc (suc d))) ms)))
    (both (three-total {d = d} f q h ms) (trans (two-total {d = d} f (λ k j → q k j i) (λ k j z → h k j i (inl z)) (near t i ms))
      (near-pairs i ms (λ k j → f (q k j i)) (λ k j z → h k j i (inr (inl z))) λ k j z → h k j i (inr (inr z)))))

------------------------------------------------------------------------
-- 2. The members that are named

module _ (t : Ledger n) where

  -- No two of them are apart.
  Neighbours : Four n → Set
  Neighbours (four a b c e) = ((apart t a b ≡ false) × ((apart t a c ≡ false) × (apart t a e ≡ false))) × ((apart t b c ≡ false) × ((apart t b e ≡ false) × (apart t c e ≡ false)))

  in-near : (i : Var n) (ms : List (Var n)) (m : Var n) → m ∈ near t i ms → (m ∈ ms) × (apart t m i ≡ false)
  in-near i (k ∷ ms) m = by (apart t k i) refl
    where
    by : (b : Bool) → apart t k i ≡ b → m ∈ choose b (near t i ms) (k ∷ near t i ms) → (m ∈ (k ∷ ms)) × (apart t m i ≡ false)
    by true  _ p       = let q , r = in-near i ms m p in inr q , r
    by false u (inl e) = inl e , subst (λ m → apart t m i ≡ false) e u
    by false u (inr p) = let q , r = in-near i ms m p in inr q , r

private
  ++-either : (xs ys : List A) (a : A) → a ∈ (xs ++ ys) → (a ∈ xs) ⊎ (a ∈ ys)
  ++-either []       ys a m       = inr m
  ++-either (x ∷ xs) ys a (inl e) = inl (inl e)
  ++-either (x ∷ xs) ys a (inr m) = by (++-either xs ys a m)
    where
    by : (a ∈ xs) ⊎ (a ∈ ys) → (a ∈ (x ∷ xs)) ⊎ (a ∈ ys)
    by (inl k) = inl (inr k)
    by (inr k) = inr k

module _ (t : Ledger n) where

  -- Where an entry of the lists comes from: some i of the list, and the group with its neighbours
  from-ends : {B : Set} (f : Var n → B) (ms : List (Var n)) (b : B) → b ∈ ends f (groups t (suc d) ms) → Σ (Var n) λ m → (m ∈ ms) × (f m ≡ b)
  from-ends         f (m ∷ ms) b (inl e) = m , inl refl , e
  from-ends {d = d} f (m ∷ ms) b (inr p) = let k , q , e = from-ends {d = d} f ms b p in k , inr q , e

  from-below : {B : Set} (f : Var n → Groups d (Var n) → List B) (ms : List (Var n)) (b : B) → b ∈ below f (groups t (suc d) ms) →
               Σ (Var n) λ i → Σ (List (Var n)) λ ks → (i ∈ ms) × (((k : Var n) → k ∈ ks → (k ∈ ms) × (apart t k i ≡ false)) × (b ∈ f i (groups t d ks)))
  from-below {d = d} f (i ∷ ms) b p = by (++-either (f i (groups t d (near t i ms))) (below f (groups t (suc d) ms)) b p)
    where
    by : _ → Σ (Var n) λ i′ → Σ (List (Var n)) λ ks → (i′ ∈ (i ∷ ms)) × (((k : Var n) → k ∈ ks → (k ∈ (i ∷ ms)) × (apart t k i′ ≡ false)) × (b ∈ f i′ (groups t d ks)))
    by (inl q) = i , near t i ms , inl refl , (λ k r → let s , u = in-near t i ms k r in inr s , u) , q
    by (inr q) = let i′ , ks , s , h , r = from-below f ms b q in i′ , ks , inr s , (λ k v → let w , u = h k v in inr w , u) , r

  -- Four that are named are neighbours of each other.
  fours-right : (ms : List (Var n)) (f : Four n) → f ∈ fours-in (groups t 4 ms) → Neighbours t f
  fours-right ms f p =
    let i , is , _ , hi , p₁ = from-below _ ms f p
        j , js , j∈ , hj , p₂ = from-below _ is f p₁
        k , ks , k∈ , hk , p₃ = from-below _ js f p₂
        m , m∈ , e = from-ends {d = 0} (λ m → four m k j i) ks f p₃
        m-js , mk = hk m m∈
        m-is , mj = hj m m-js
        k-is , kj = hj k k∈
    in subst (Neighbours t) e ((mk , mj , snd (hi m m-is)) , (kj , snd (hi k k-is) , snd (hi j j∈)))

------------------------------------------------------------------------

module Certain {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
               (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
               (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Sums meet number using (singles ; pairs ; with-each ; met-with)
  open Pairs d Shows listed meet meet-exact number number-right using (Some ; Rare ; Lone)
  open Kept d Shows listed meet meet-exact number number-right using (fewer)
  open Numbers d Shows listed meet meet-exact number number-right using (same-number)
  open Two d Shows listed meet meet-exact number number-right using (Sound)
  open Finish d Shows listed meet meet-exact number number-right using (Inside)
  open Fourth d Shows listed meet meet-exact number number-right using (triples ; Thin ; thin-exact ; some-met)
  open Decides d Shows listed meet meet-exact number number-right using (read-right ; all-read ; ledger-after ; sound-after)

  private
    into : (x y : X) (v : A) → Shows x v → Shows y v → Shows (meet x y) v
    into x y v p q = snd (meet-exact x y v) (p , q)

    out : (x y : X) (v : A) → Shows (meet x y) v → Shows x v × Shows y v
    out x y v = fst (meet-exact x y v)

    inside-empty : (x y : X) → ((v : A) → Shows x v → Shows y v) → number y ≡ 0 → number x ≡ 0
    inside-empty x y h e = no-more (number x) (subst (number x ≤_) e (fewer x y h))

    shows-nothing : (x : X) → number x ≡ 0 → (v : A) → Shows x v → ⊥
    shows-nothing x e v p = none (fst (listed x)) (trans (number-right x (fst (listed x)) (snd (listed x))) e) (snd (snd (snd (listed x)) v) p)
      where
      none : (xs : List A) → size xs ≡ 0 → v ∈ xs → ⊥
      none []       _  ()
      none (x ∷ xs) () _

  module _ {n : Nat} (xs : Family X n) where
    private
      N     = each number xs
      asked = answer meet number xs

      members : Family (Var n) m → Family X m
      members = each (at xs)

    ------------------------------------------------------------------
    -- 3. The sums over the names are those of the theorem.

    private
      each-sum : (ms : Family (Var n) m) (i : Var n) → sum-over (names ms) (λ m → asked (pair m i)) ≡ with-each (members ms) (at xs i)
      each-sum {zero}  _        i = refl
      each-sum {suc m} (ms , j) i = cong (_+ asked (pair j i)) (each-sum ms i)

      pairs-sum : (ms : Family (Var n) m) → pair-sum (names ms) (λ m i → asked (pair m i)) ≡ pairs (members ms)
      pairs-sum {zero}  _        = refl
      pairs-sum {suc m} (ms , i) = both (pairs-sum ms) (each-sum ms i)

      thirds-sum : (ms : Family (Var n) m) (j i : Var n) → sum-over (names ms) (λ k → asked (triple k j i)) ≡ with-each (met-with (members ms) (at xs i)) (meet (at xs j) (at xs i))
      thirds-sum {zero}  _        j i = refl
      thirds-sum {suc m} (ms , k) j i = both (thirds-sum ms j i) (same-number (meet (meet z y) x) (meet (meet z x) (meet y x)) λ v →
          (λ p → let q , c = out (meet z y) x v p ; a , b = out z y v q in into (meet z x) (meet y x) v (into z x v a c) (into y x v b c))
        , λ p → let q , r = out (meet z x) (meet y x) v p ; a , c = out z x v q ; b , _ = out y x v r in into (meet z y) x v (into z y v a b) c)
        where
        z = at xs k
        y = at xs j
        x = at xs i

      inner-sum : (ms : Family (Var n) m) (i : Var n) → pair-sum (names ms) (λ k j → asked (triple k j i)) ≡ pairs (met-with (members ms) (at xs i))
      inner-sum {zero}  _        i = refl
      inner-sum {suc m} (ms , j) i = both (inner-sum ms i) (thirds-sum ms j i)

      triples-sum : (ms : Family (Var n) m) → triple-sum (names ms) (λ k j i → asked (triple k j i)) ≡ triples (members ms)
      triples-sum {zero}  _        = refl
      triples-sum {suc m} (ms , i) = both (triples-sum ms) (inner-sum ms i)

      everyone-is : members (everyone n) ≡ xs
      everyone-is = same-family (each (at xs) (everyone n)) xs λ i → trans (at-each (at xs) (everyone n) i) (cong (at xs) (at-everyone n i))

      singles-are : (ys : Family X m) → all-singles (each number ys) ≡ singles ys
      singles-are {zero}  _        = refl
      singles-are {suc m} (ys , y) = cong (_+ number y) (singles-are ys)

    ------------------------------------------------------------------
    -- 4. No four that are neighbours of each other: no tuple is in four members.

    -- None of these groups of names has only members that show v.
    Few : Nat → List (Var n) → A → Set
    Few zero    _        v = ⊥
    Few (suc k) []       v = ⊤
    Few (suc k) (i ∷ ms) v = (Shows (at xs i) v → Few k ms v) × Few (suc k) ms v

    private
      -- What the new member shares with two earlier ones
      few-lone : (ms : Family (Var n) m) (i j : Var n) (v : A) → (Shows (at xs i) v → Shows (at xs j) v → Few 2 (names ms) v) → Lone (met-with (members ms) (at xs i)) (meet (at xs j) (at xs i)) v
      few-lone {zero}  _        i j v h = tt
      few-lone {suc m} (ms , k) i j v h = few-lone ms i j v (λ p q → snd (h p q)) , λ s p q →
        let r , x = snd (some-met (members ms) (at xs i) v) s
        in nobody ms (fst (h x (fst (out (at xs j) (at xs i) v q))) (fst (out (at xs k) (at xs i) v p))) r
        where
        nobody : {m : Nat} (ms : Family (Var n) m) → Few 1 (names ms) v → Some (members ms) v → ⊥
        nobody {suc m} (ms , k) (_ , h) (inl s) = nobody ms h s
        nobody {suc m} (ms , k) (h , _) (inr s) = h s

      few-rare : (ms : Family (Var n) m) (i : Var n) (v : A) → (Shows (at xs i) v → Few 3 (names ms) v) → Rare (met-with (members ms) (at xs i)) v
      few-rare {zero}  _        i v h = tt
      few-rare {suc m} (ms , j) i v h = few-rare ms i v (λ p → snd (h p)) , few-lone ms i j v λ p q → fst (h p) q

    few-thin : (ms : Family (Var n) m) (v : A) → Few 4 (names ms) v → Thin (members ms) v
    few-thin {zero}  _        v h       = tt
    few-thin {suc m} (ms , i) v (h , g) = few-thin ms v g , few-rare ms i v h

    module _ (t : Ledger n) (s : Sound xs t) where

      -- Members that the ledger calls apart share nothing.
      apart-empty : (a b : Var n) → apart t a b ≡ true → number (meet (at xs a) (at xs b)) ≡ 0
      apart-empty a b z = no-more _ (subst (number (meet (at xs a) (at xs b)) ≤_) (is-none _ z) (fst (snd (fst s a b))))

      private
        -- What was left out can't show v either.
        few-near : (k : Nat) (i : Var n) (ms : List (Var n)) (v : A) → Shows (at xs i) v → Few k (near t i ms) v → Few k ms v
        few-near zero    i ms       v p ()
        few-near (suc k) i []       v p h = tt
        few-near (suc k) i (m ∷ ms) v p = by (apart t m i) refl
          where
          by : (b : Bool) → apart t m i ≡ b → Few (suc k) (choose b (near t i ms) (m ∷ near t i ms)) v → Few (suc k) (m ∷ ms) v
          by true  z h       = (λ q → ⊥-elim (shows-nothing _ (apart-empty m i z) v (into (at xs m) (at xs i) v q p))) , few-near (suc k) i ms v p h
          by false _ (h , g) = (λ q → few-near k i ms v p (h q)) , few-near (suc k) i ms v p g

        fewer-groups : (k : Nat) {i : Var n} {ms : List (Var n)} {v : A} → (Shows (at xs i) v → Few k (near t i ms) v) → Shows (at xs i) v → Few k ms v
        fewer-groups k {i} {ms} {v} h p = few-near k i ms v p (h p)

        no-four : (ms : List (Var n)) (v : A) → fours-in (groups t 4 ms) ≡ [] → Few 4 ms v
        no-four = go₄
          where
          go₁ : {B : Set} (f : Var n → B) (ms : List (Var n)) (v : A) → ends f (groups t 1 ms) ≡ [] → Few 1 ms v
          go₁ f []       v e = tt
          go₁ f (_ ∷ _)  v ()
          go₂ : {B : Set} (f : Var n → Var n → B) (ms : List (Var n)) (v : A) → below (λ k → ends (f k)) (groups t 2 ms) ≡ [] → Few 2 ms v
          go₂ f []       v e = tt
          go₂ f (i ∷ ms) v e = let p , q = nil-++ (ends (f i) (groups t 1 (near t i ms))) _ e in fewer-groups 1 (λ _ → go₁ (f i) (near t i ms) v p) , go₂ f ms v q
          go₃ : {B : Set} (f : Var n → Var n → Var n → B) (ms : List (Var n)) (v : A) → below (λ j → below (λ k → ends (f j k))) (groups t 3 ms) ≡ [] → Few 3 ms v
          go₃ f []       v e = tt
          go₃ f (i ∷ ms) v e = let p , q = nil-++ (below (λ k → ends (f i k)) (groups t 2 (near t i ms))) _ e in fewer-groups 2 (λ _ → go₂ (f i) (near t i ms) v p) , go₃ f ms v q
          go₄ : (ms : List (Var n)) (v : A) → fours-in (groups t 4 ms) ≡ [] → Few 4 ms v
          go₄ []       v e = tt
          go₄ (i ∷ ms) v e = let p , q = nil-++ (below (λ j → below (λ k → ends (λ m → four m k j i))) (groups t 3 (near t i ms))) _ e
                             in fewer-groups 3 (λ _ → go₃ (λ j k m → four m k j i) (near t i ms) v p) , go₄ ms v q

      -- Of any four members the ledger knows two to be apart. So no tuple is in four of them.
      nothing-in-four : fours-in (all-groups t) ≡ [] → (v : A) → Thin xs v
      nothing-in-four e v = subst (λ ys → Thin ys v) everyone-is (few-thin (everyone n) v (no-four (names (everyone n)) v e))

      ----------------------------------------------------------------
      -- 5. The questions that are read have the whole sums.

      pairs-total : total asked (pairs-in (all-groups t)) ≡ pairs xs
      pairs-total = trans (two-total t {d = 2} asked pair apart-empty (names (everyone n))) (trans (pairs-sum (everyone n)) (cong pairs everyone-is))

      triples-total : total asked (triples-in (all-groups t)) ≡ triples xs
      triples-total = trans (three-total t {d = 1} asked triple empty (names (everyone n))) (trans (triples-sum (everyone n)) (cong triples everyone-is))
        where
        empty : (k j i : Var n) → (apart t k j ≡ true) ⊎ ((apart t k i ≡ true) ⊎ (apart t j i ≡ true)) → asked (triple k j i) ≡ 0
        empty k j i (inl z)       = inside-empty _ (meet (at xs k) (at xs j)) (λ v p → fst (out _ _ v p)) (apart-empty k j z)
        empty k j i (inr (inl z)) = inside-empty _ (meet (at xs k) (at xs i)) (λ v p → let q , c = out _ _ v p in into _ _ v (fst (out _ _ v q)) c) (apart-empty k i z)
        empty k j i (inr (inr z)) = inside-empty _ (meet (at xs j) (at xs i)) (λ v p → let q , c = out _ _ v p in into _ _ v (snd (out _ _ v q)) c) (apart-empty j i z)

      ----------------------------------------------------------------
      -- 6. The verdict

      private
        G = all-groups t
        P = read N t (pairs-in G)
        R = read N t (triples-in G)

        decided-is : (w : Nat) (fs : List (Four n)) (p r : Reading n) (u : Nat) → decided w fs p r ≡ number-is u →
                     (fs ≡ []) × ((missing p ≡ []) × ((missing r ≡ []) × ((w + amount r) - amount p ≡ u)))
        decided-is w []       (reading p [])      (reading r [])      u e = refl , refl , refl , cong (λ { (number-is v) → v ; _ → u }) e
        decided-is w []       (reading p [])      (reading r (_ ∷ _)) u ()
        decided-is w []       (reading p (_ ∷ _)) _                   u ()
        decided-is w (_ ∷ _)  _                   _                   u ()

      module _ (us : List A) (U : Listing d (Some xs) us) where

        verdict-right : (u : Nat) → verdict N t ≡ number-is u → size us ≡ u
        verdict-right u e = by (decided-is (all-singles N) (fours-in G) P R u e)
          where
          by : _ → size us ≡ u
          by (f , p , r , o) = trans (sym (taken-back (size us) (amount P) (all-singles N + amount R)
            (trans (cong (size us +_) (trans (read-right xs t s (pairs-in G) p) pairs-total))
              (trans (thin-exact xs us U (nothing-in-four f)) (sym (both (singles-are xs) (trans (read-right xs t s (triples-in G) r) triples-total))))))) o

        -- Limits that were safe are still safe.
        closed-inside : (k : Limits) → Inside k (size us) → Inside (closed-by (verdict N t) k) (size us)
        closed-inside k h = by (verdict N t) refl
          where
          by : (v : Verdict n) → verdict N t ≡ v → Inside (closed-by v k) (size us)
          by (number-is u) e = subst (λ w → Inside (from-to w w) (size us)) (verdict-right u e) (≤-refl (size us) , ≤-refl (size us))
          by (crowded _ _) _ = h
          by (lacking _ _) _ = h

    -- Four are only named if no two of them are apart by the ledger.
    crowded-right : (t : Ledger n) (f : Four n) (fs : List (Four n)) → verdict N t ≡ crowded f fs → Neighbours t f
    crowded-right t f fs e = fours-right t (names (everyone n)) f (by (fours-in (all-groups t)) _ _ e)
      where
      by : (gs : List (Four n)) (P R : Reading n) → decided (all-singles N) gs P R ≡ crowded f fs → f ∈ gs
      by (g ∷ _) _                   _                   e = inl (cong (λ { (crowded h _) → h ; _ → g }) e)
      by []      (reading _ (_ ∷ _)) _                   ()
      by []      (reading _ [])      (reading _ (_ ∷ _)) ()
      by []      (reading _ [])      (reading _ [])      ()

    -- Nothing more is needed than what the verdict asks for.
    enough : (t : Ledger n) → fours-in (all-groups t) ≡ [] → AllHave meet number xs N t (pairs-in (all-groups t)) → AllHave meet number xs N t (triples-in (all-groups t)) →
             Σ Nat λ u → verdict N t ≡ number-is u
    enough t e p r = by (fours-in (all-groups t)) (read N t (pairs-in (all-groups t))) (read N t (triples-in (all-groups t))) e (all-read xs t _ p) (all-read xs t _ r)
      where
      by : (fs : List (Four n)) (P R : Reading n) → fs ≡ [] → missing P ≡ [] → missing R ≡ [] → Σ Nat λ u → decided (all-singles N) fs P R ≡ number-is u
      by _ (reading p _) (reading r _) refl refl refl = _ , refl

------------------------------------------------------------------------
-- 7. CA27F's blocks, with the ledger that CA32R's client has after these parts

module _ {j n : Nat} (which : Choice n) (way : Way j) (as : Family (Block j) n) (tried : Hints n) (steps : List Step) (period : Maybe Nat) where
  private
    open module V = Certain (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right
    module W = Decides (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right
    zs = zeros way as tried
    e  = zeros-empty way as tried

  module _ (parts : List Nat) (us : List (Val j)) (U : Lists (D.Some as) us) where
    private
      T = known-after which way as tried steps period parts
      S = W.sound-after as zs e which steps period parts

    union-is : (u : Nat) → verdict (each tuples as) T ≡ number-is u → size us ≡ u
    union-is = V.verdict-right as T S us U

    -- CA32R's own limits, and then the verdict
    union-closed : let k = closed-by (verdict (each tuples as) T) (after-parts which way tried steps period parts as) in (lowest k ≤ size us) × (size us ≤ highest k)
    union-closed = V.closed-inside as T S us U _ (union-around which way as tried steps period us U parts)
