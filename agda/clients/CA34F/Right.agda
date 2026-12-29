{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34F, the theorems, for any four members that each show finitely many tuples and are closed: with any three
-- tuples a member shows their sum.
--
-- * If all four share something, the number they share passes the six tests. So it is among the candidates.
-- * The number of any triple passes them too, if the triple isn't empty. So the tests never take away the
--   least triple, and the upper limit stays where it is.
--
-- That CA27F's blocks are closed isn't proved here. It is a hypothesis.
module CA34F.Right where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _*_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (test-true ; choose ; +-suc)
open import CA13H.Language using (Val ; _⇔_)
open import CA15C.Finite using (size ; val-discrete)
open import CA27F.Exact using (Shows ; shown ; shown-lists ; joint-exact ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA28P.Lists using (Listing)
open import CA30R.Ledger using (lowest ; highest)
open import CA33E.Interval
open import CA33E.Right using (module Interval)
open import CA34F.Bound
open import CA34F.Filter
open import CA34F.Third

------------------------------------------------------------------------
-- 1. The six inequalities, and what the program makes of them

Holds : Nat → List ((Nat × Nat) × Nat) → Set
Holds q []                   = ⊤
Holds q (((u , v) , p) ∷ ts) = (u * v ≤ p * q) × Holds q ts

private
  passes : (q : Nat) (ts : List ((Nat × Nat) × Nat)) → Holds q ts → pass q ts ≡ true
  passes q []                   _        = refl
  passes q (((u , v) , p) ∷ ts) (h , hs) = trans (cong (λ b → choose b (pass q ts) false) (test-true (u * v) (p * q) h)) (passes q ts hs)

  allowed : (c : Proper) (q : Nat) → (1 ≤ q → Holds q (tests c)) → allows c q ≡ true
  allowed c zero    h = refl
  allowed c (suc q) h = passes (suc q) (tests c) (h tt)

  in-kept : (c : Proper) (q n : Nat) → allows c (n + q) ≡ true → (k : Nat) → suc n ≤ k → (n + q) ∈ kept-from c q k
  in-kept c q zero    a (suc k) _ = subst (λ b → q ∈ choose b (q ∷ kept-from c (suc q) k) (kept-from c (suc q) k)) (sym a) (inl refl)
  in-kept c q (suc n) a (suc k) l = by (allows c q) (subst (_∈ kept-from c (suc q) k) (+-suc n q) (in-kept c (suc q) n (subst (λ r → allows c r ≡ true) (sym (+-suc n q)) a) k l))
    where
    by : {r : Nat} (b : Bool) → r ∈ kept-from c (suc q) k → r ∈ choose b (q ∷ kept-from c (suc q) k) (kept-from c (suc q) k)
    by true  i = inr i
    by false i = i

  between-kept : (c : Proper) (l h q : Nat) → l ≤ q → q ≤ h → allows c q ≡ true → q ∈ kept-from c l (suc h - l)
  between-kept c l h q p r a = subst (_∈ kept-from c l (suc h - l)) (restore l q p) (in-kept c l (q - l) (subst (λ r → allows c r ≡ true) (sym (restore l q p)) a) (suc h - l) (room l q h p r))
    where
    restore : (l q : Nat) → l ≤ q → (q - l) + l ≡ q
    restore zero    q       _ = plus-zero q
      where
      plus-zero : (n : Nat) → n + 0 ≡ n
      plus-zero zero    = refl
      plus-zero (suc n) = cong suc (plus-zero n)
    restore (suc l) (suc q) p = trans (+-suc (q - l) l) (cong suc (restore l q p))
    room : (l q h : Nat) → l ≤ q → q ≤ h → suc (q - l) ≤ (suc h - l)
    room zero    q       h       _ r = r
    room (suc l) (suc q) (suc h) p r = room l q h p r

-- What is in the interval and passes is among the candidates.
candidate : (c : Proper) (q : Nat) → lowest (four-limits c) ≤ q → q ≤ highest (four-limits c) → allows c q ≡ true → q ∈ candidates c
candidate c q l h a = between-kept c (lowest (four-limits c)) (highest (four-limits c)) q l h a

------------------------------------------------------------------------
-- 2. Members that are closed

module Closely {j : Nat} {X : Set} (Shows : X → Val j → Set) (listed : (x : X) → Σ (List (Val j)) (Listing (val-discrete j) (Shows x)))
               (meet : X → X → X) (meet-exact : (x y : X) (v : Val j) → Shows (meet x y) v ⇔ (Shows x v × Shows y v))
               (number : X → Nat) (number-right : (x : X) (xs : List (Val j)) → Listing (val-discrete j) (Shows x) xs → size xs ≡ number x) where

  open Interval (val-discrete j) Shows listed meet meet-exact number number-right public using (numbers ; four-between)

  private
    counted : (x : X) → size (fst (listed x)) ≡ number x
    counted x = number-right x (fst (listed x)) (snd (listed x))

    Part : X → X → Set
    Part x y = (v : Val j) → Shows x v → Shows y v

    left : (x y : X) → Part (meet x y) x
    left x y v s = fst (fst (meet-exact x y v) s)

    right : (x y : X) → Part (meet x y) y
    right x y v s = snd (fst (meet-exact x y v) s)

    Goes : X → X → X → Set
    Goes s t x = Follows j (Shows s) (Shows t) (Shows x)

    -- A closed member goes along if one of the two is a part of it,
    with-left : (s t x : X) → Closed j (Shows x) → Part s x → Goes s t x
    with-left s t x c i o u u₀ v v₀ ho hu hu₀ _ _ _ = c o u u₀ ho (i u hu) (i u₀ hu₀)

    with-right : (s t x : X) → Closed j (Shows x) → Part t x → Goes s t x
    with-right s t x c i o u u₀ v v₀ ho _ _ hv hv₀ e = subst (Shows x) e (c o v v₀ ho (i v hv) (i v₀ hv₀))

    -- and what two show together goes along if both do.
    with-both : (s t x y : X) → Goes s t x → Goes s t y → Goes s t (meet x y)
    with-both s t x y f g o u u₀ v v₀ ho hu hu₀ hv hv₀ e =
      snd (meet-exact x y (sum j o u u₀)) (f o u u₀ v v₀ (left x y o ho) hu hu₀ hv hv₀ e , g o u u₀ v v₀ (right x y o ho) hu hu₀ hv hv₀ e)

    some : (x : X) → 1 ≤ number x → Σ (Val j) (Shows x)
    some x l = by (fst (listed x)) (subst (1 ≤_) (sym (counted x)) l) λ v m → fst (snd (snd (listed x)) v) m
      where
      by : (xs : List (Val j)) → 1 ≤ size xs → ((v : Val j) → v ∈ xs → Shows x v) → Σ (Val j) (Shows x)
      by (v ∷ _) _ h = v , h v (inl refl)

  meet-closed : (x y : X) → Closed j (Shows x) → Closed j (Shows y) → Closed j (Shows (meet x y))
  meet-closed x y c e u v w hu hv hw = snd (meet-exact x y (sum j u v w))
    (c u v w (left x y u hu) (left x y v hv) (left x y w hw) , e u v w (right x y u hu) (right x y v hv) (right x y w hw))

  -- The inequality for two parts s and t of a closed member p, and any x that goes along
  product-fits : (p s t x : X) → Closed j (Shows p) → Part s p → Part t p → Goes s t x → 1 ≤ number x → number s * number t ≤ number p * number x
  product-fits p s t x c i k g l = same (counted p) (counted s) (counted t) (counted x)
    (product-bound (fst (listed p)) (fst (listed s)) (fst (listed t)) (fst (listed x)) (snd (listed p)) (snd (listed s)) (snd (listed t)) (snd (listed x)) c i k g (fst o) (snd o))
    where
    o = some x l
    same : {p p′ s s′ t t′ x x′ : Nat} → p ≡ p′ → s ≡ s′ → t ≡ t′ → x ≡ x′ → s * t ≤ p * x → s′ * t′ ≤ p′ * x′
    same refl refl refl refl h = h

  module _ (a b c e : X) (closed-a : Closed j (Shows a)) (closed-b : Closed j (Shows b)) (closed-c : Closed j (Shows c)) (closed-e : Closed j (Shows e)) where

    private
      ab = meet a b
      ac = meet a c
      ae = meet a e
      bc = meet b c
      be = meet b e
      ce = meet c e
      abc = meet ab c
      abe = meet ab e
      ace = meet ac e
      bce = meet bc e

      then : (x y z : X) → Part x y → Part y z → Part x z
      then x y z i k v s = k v (i v s)

      -- The members of the triples
      abc-a = then abc ab a (left ab c) (left a b)
      abc-b = then abc ab b (left ab c) (right a b)
      abc-c = right ab c
      abe-a = then abe ab a (left ab e) (left a b)
      abe-b = then abe ab b (left ab e) (right a b)
      abe-e = right ab e
      ace-a = then ace ac a (left ac e) (left a c)
      ace-c = then ace ac c (left ac e) (right a c)
      ace-e = right ac e
      bce-b = then bce bc b (left bc e) (left b c)
      bce-c = then bce bc c (left bc e) (right b c)
      bce-e = right bc e

      in-two : (s x y : X) → Part s x → Part s y → Part s (meet x y)
      in-two s x y i k v h = snd (meet-exact x y v) (i v h , k v h)

      -- Two different triples s and t have all four members between them. So each member goes along, and so does what
      -- some of them have in common.
      All-go : X → X → Set
      All-go s t = (Goes s t a × Goes s t b) × (Goes s t c × Goes s t e)

      Common : X → Set
      Common x = (s t : X) → All-go s t → Goes s t x

      six : (x : X) → Common x → 1 ≤ number x → Holds (number x) (tests (numbers a b c e))
      six x g l =
          product-fits ab abc abe x (meet-closed a b closed-a closed-b) (left ab c) (left ab e)
            (g abc abe ((L abc abe a closed-a abc-a , L abc abe b closed-b abc-b) , (L abc abe c closed-c abc-c , R abc abe e closed-e abe-e))) l
        , product-fits ac abc ace x (meet-closed a c closed-a closed-c) (in-two abc a c abc-a abc-c) (left ac e)
            (g abc ace ((L abc ace a closed-a abc-a , L abc ace b closed-b abc-b) , (L abc ace c closed-c abc-c , R abc ace e closed-e ace-e))) l
        , product-fits ae abe ace x (meet-closed a e closed-a closed-e) (in-two abe a e abe-a abe-e) (in-two ace a e ace-a ace-e)
            (g abe ace ((L abe ace a closed-a abe-a , L abe ace b closed-b abe-b) , (R abe ace c closed-c ace-c , L abe ace e closed-e abe-e))) l
        , product-fits bc abc bce x (meet-closed b c closed-b closed-c) (in-two abc b c abc-b abc-c) (left bc e)
            (g abc bce ((L abc bce a closed-a abc-a , L abc bce b closed-b abc-b) , (L abc bce c closed-c abc-c , R abc bce e closed-e bce-e))) l
        , product-fits be abe bce x (meet-closed b e closed-b closed-e) (in-two abe b e abe-b abe-e) (in-two bce b e bce-b bce-e)
            (g abe bce ((L abe bce a closed-a abe-a , L abe bce b closed-b abe-b) , (R abe bce c closed-c bce-c , L abe bce e closed-e abe-e))) l
        , product-fits ce ace bce x (meet-closed c e closed-c closed-e) (in-two ace c e ace-c ace-e) (in-two bce c e bce-c bce-e)
            (g ace bce ((L ace bce a closed-a ace-a , R ace bce b closed-b bce-b) , (L ace bce c closed-c ace-c , L ace bce e closed-e ace-e))) l
        , tt
        where
        L = with-left
        R = with-right

      go-abc : Common abc
      go-abc s t ((ga , gb) , (gc , ge)) = with-both s t ab c (with-both s t a b ga gb) gc

    every : X
    every = meet abc e

    -- 1. The positive number that all four share, for the six pairs
    four-fits : 1 ≤ number every → Holds (number every) (tests (numbers a b c e))
    four-fits = six every λ s t g → with-both s t abc e (go-abc s t g) (snd (snd g))

    four-allowed : allows (numbers a b c e) (number every) ≡ true
    four-allowed = allowed (numbers a b c e) (number every) four-fits

    -- 2. It is among the candidates.
    four-kept : number every ∈ candidates (numbers a b c e)
    four-kept = candidate (numbers a b c e) (number every) (fst (four-between a b c e)) (snd (four-between a b c e)) four-allowed

    -- 3. So does every triple pass, whatever all four share. The tests never lower the upper limit to less than the least triple.
    triples-allowed : ((allows (numbers a b c e) (number abc) ≡ true) × (allows (numbers a b c e) (number abe) ≡ true))
                    × ((allows (numbers a b c e) (number ace) ≡ true) × (allows (numbers a b c e) (number bce) ≡ true))
    triples-allowed =
        ( allowed (numbers a b c e) (number abc) (six abc go-abc)
        , allowed (numbers a b c e) (number abe) (six abe λ s t ((ga , gb) , (gc , ge)) → with-both s t ab e (with-both s t a b ga gb) ge))
      , ( allowed (numbers a b c e) (number ace) (six ace λ s t ((ga , gb) , (gc , ge)) → with-both s t ac e (with-both s t a c ga gc) ge)
        , allowed (numbers a b c e) (number bce) (six bce λ s t ((ga , gb) , (gc , ge)) → with-both s t bc e (with-both s t b c gb gc) ge))

    -- 4. So if the upper limit is one of the triples, it is still there.
    Of-triples : Nat → Set
    Of-triples n = ((n ≡ number abc) ⊎ (n ≡ number abe)) ⊎ ((n ≡ number ace) ⊎ (n ≡ number bce))

    top-kept : Of-triples (highest (four-limits (numbers a b c e))) → highest (four-limits (numbers a b c e)) ∈ candidates (numbers a b c e)
    top-kept h = candidate (numbers a b c e) top (≤-trans (lowest (four-limits (numbers a b c e))) (number every) top (fst (four-between a b c e)) (snd (four-between a b c e))) (≤-refl top) (by h)
      where
      top = highest (four-limits (numbers a b c e))
      by : Of-triples top → allows (numbers a b c e) top ≡ true
      by (inl (inl is)) = subst (λ n → allows (numbers a b c e) n ≡ true) (sym is) (fst (fst triples-allowed))
      by (inl (inr is)) = subst (λ n → allows (numbers a b c e) n ≡ true) (sym is) (snd (fst triples-allowed))
      by (inr (inl is)) = subst (λ n → allows (numbers a b c e) n ≡ true) (sym is) (fst (snd triples-allowed))
      by (inr (inr is)) = subst (λ n → allows (numbers a b c e) n ≡ true) (sym is) (snd (snd triples-allowed))

------------------------------------------------------------------------
-- 3. CA27F's blocks, if they are closed

module OfBlocks {j : Nat} = Closely {j} Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right
