{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38C: a decision for lists of ANY length. CA37C's decision comes first and keeps its answers. Where it finds nothing, only z can need more, and
-- then three answers, one to each draw.
module CA38C.Decide where

open import Kics.Base
open import Kics.Bag hiding (one)
open import Kics.Runtime hiding (exact; run; sound)
open import CA31A.Stock using (Answer) renaming (yes to says-yes; no to says-no)
open import CA35B.Rows using (Of)
open import CA35C.Asked
open import CA35C.Chain using (tree-at)
open import CA37C.Decide hiding (ask-without; as-before; Honest; ask-right)
import CA37C.Decide as Two
open import CA37C.Rows
open import CA38C.Needed

------------------------------------------------------------------------
-- 1. Three answers, one to each draw, at the depths below b

private
  at-depths : Nat → List (Nat × Answer)
  at-depths zero    = []
  at-depths (suc k) = at-depths k ++ ((k , says-no) ∷ (k , says-yes) ∷ [])

  triples : Nat → List Answers
  triples b = each (at-depths b) λ p → each (at-depths b) λ q → each (at-depths b) λ r → one-each (just p) (just q) (just r) ∷ []

  ∈-each⁺ : {A B : Set} {v : B} {x : A} (xs : List A) (f : A → List B) → x ∈ xs → v ∈ f x → v ∈ each xs f
  ∈-each⁺ (x ∷ xs) f (inl refl) i = ∈-++⁺ (f x) (inl i)
  ∈-each⁺ (x ∷ xs) f (inr j)    i = ∈-++⁺ (f x) (inr (∈-each⁺ xs f j i))

  is-there : (b k : Nat) (a : Answer) → suc k ≤ b → (k , a) ∈ at-depths b
  is-there (suc b) k a h = by (≤-or k b h)
    where
    ≤-or : (k n : Nat) → k ≤ n → (suc k ≤ n) ⊎ (k ≡ n)
    ≤-or zero    zero    h = inr refl
    ≤-or zero    (suc n) h = inl tt
    ≤-or (suc k) zero    h = ⊥-elim h
    ≤-or (suc k) (suc n) h = on (≤-or k n h)
      where
      on : (suc k ≤ n) ⊎ (k ≡ n) → (suc (suc k) ≤ suc n) ⊎ (suc k ≡ suc n)
      on (inl p) = inl p
      on (inr e) = inr (cong suc e)
    last-of : (a : Answer) → (b , a) ∈ ((b , says-no) ∷ (b , says-yes) ∷ [])
    last-of says-no  = inl refl
    last-of says-yes = inr (inl refl)
    by : (suc k ≤ b) ⊎ (k ≡ b) → (k , a) ∈ at-depths (suc b)
    by (inl p) = ∈-++⁺ (at-depths b) (inl (is-there b k a p))
    by (inr e) = ∈-++⁺ (at-depths b) (inr (subst (λ j → (j , a) ∈ ((b , says-no) ∷ (b , says-yes) ∷ [])) (sym e) (last-of a)))

------------------------------------------------------------------------
-- 2. Trying them

private
  row? : (r s : Row) → Dec (r ≡ s)
  row? (x , y , z) (x′ , y′ , z′) = by (x ≟ x′) (y ≟ y′) (z ≟ z′)
    where
    by : Dec (x ≡ x′) → Dec (y ≡ y′) → Dec (z ≡ z′) → Dec (_≡_ {A = Row} (x , y , z) (x′ , y′ , z′))
    by (yes e) (yes d) (yes c) = yes (trans (cong (λ x → x , y , z) e) (trans (cong (λ y → x′ , y , z) d) (cong (λ z → x′ , y′ , z) c)))
    by (no n)  _       _       = no λ e → n (cong fst e)
    by (yes _) (no n)  _       = no λ e → n (cong (λ r → fst (snd r)) e)
    by (yes _) (yes _) (no n)  = no λ e → n (cong (λ r → snd (snd r)) e)

  rows? : (rs ss : List Row) → Dec (rs ≡ ss)
  rows? []       []       = yes refl
  rows? []       (_ ∷ _)  = no λ ()
  rows? (_ ∷ _)  []       = no λ ()
  rows? (r ∷ rs) (s ∷ ss) = by (row? r s) (rows? rs ss)
    where
    by : Dec (r ≡ s) → Dec (rs ≡ ss) → Dec ((r ∷ rs) ≡ (s ∷ ss))
    by (yes e) (yes d) = yes (trans (cong (_∷ rs) e) (cong (s ∷_) d))
    by (no n)  _       = no λ e → n (cong (λ { [] → r ; (r ∷ _) → r }) e)
    by (yes _) (no n)  = no λ e → n (cong (λ { [] → [] ; (_ ∷ rs) → rs }) e)

-- No list of answers says it, however long, about whatever draws and depths.
Not-by-any : Answers → Nat → Which → Nat → Set
Not-by-any l b w v = (q : Answers) → Does l b w v q → ⊥

module _ (l : Answers) (b : Nat) (w : Which) (v : Nat) where

  private
    try : (qs : List Answers) → Σ Answers (Does l b w v) ⊎ ((q : Answers) → q ∈ qs → Does l b w v q → ⊥)
    try []       = inr λ _ ()
    try (q ∷ qs) = by (rows? (rows (q ++ l) b) (without l b w v))
      where
      by : Dec (Does l b w v q) → _ ⊎ _
      by (yes e) = inl (q , e)
      by (no n)  = on (try qs)
        where
        on : Σ Answers (Does l b w v) ⊎ ((r : Answers) → r ∈ qs → Does l b w v r → ⊥) → Σ Answers (Does l b w v) ⊎ ((r : Answers) → r ∈ (q ∷ qs) → Does l b w v r → ⊥)
        on (inl f) = inl f
        on (inr k) = inr λ { r (inl e) d → n (subst (Does l b w v) (sym e) d) ; r (inr i) d → k r i d }

  -- x and y never need more than CA37C tries.
  two-do : Not-by-two l b w v → place w ≤ 2 → Not-by-any l b w v
  two-do n h q d = let p , r , s , e , few = one-each-is-enough l b w v q d in n (one-each p r s) (fewer (place w) 2 (one-each p r s) h few) e
    where
    fewer : (m n : Nat) (q : Answers) → m ≤ n → AtMost m q → AtMost n q
    fewer m       n       []      h a = tt
    fewer zero    n       (_ ∷ q) h a = ⊥-elim a
    fewer (suc m) zero    (_ ∷ q) h a = ⊥-elim h
    fewer (suc m) (suc n) (_ ∷ q) h a = fewer m n q h a

  three-do : Not-by-two l b w v → ((q : Answers) → q ∈ triples b → Does l b w v q → ⊥) → Not-by-any l b w v
  three-do n k q d = let p , r , s , e , _ = one-each-is-enough l b w v q d in by p r s e
    where
    -- An answer that nobody asks for can go, and then two are left.
    low-or-few : (p r s : Nat × Answer) → let q = one-each (just p) (just r) (just s) in (q ∈ triples b) ⊎ AtMost 2 (tidy b q)
    low-or-few (i , a) (j , c) (m , d) with within i b in e₁ | within j b in e₂ | within m b in e₃
    ... | inl x | inl y | inl z = inl (∈-each⁺ (at-depths b) _ (is-there b i a x) (∈-each⁺ (at-depths b) _ (is-there b j c y) (∈-each⁺ (at-depths b) _ (is-there b m d z) (inl refl))))
    ... | inl _ | inl _ | inr _ = inr tt
    ... | inl _ | inr _ | inl _ = inr tt
    ... | inl _ | inr _ | inr _ = inr tt
    ... | inr _ | inl _ | inl _ = inr tt
    ... | inr _ | inl _ | inr _ = inr tt
    ... | inr _ | inr _ | inl _ = inr tt
    ... | inr _ | inr _ | inr _ = inr tt
    by : (p r s : New) → Does l b w v (one-each p r s) → ⊥
    by nothing nothing nothing = n (one-each nothing nothing nothing) tt
    by nothing nothing (just s) = n (one-each nothing nothing (just s)) tt
    by nothing (just r) nothing = n (one-each nothing (just r) nothing) tt
    by nothing (just r) (just s) = n (one-each nothing (just r) (just s)) tt
    by (just p) nothing nothing = n (one-each (just p) nothing nothing) tt
    by (just p) nothing (just s) = n (one-each (just p) nothing (just s)) tt
    by (just p) (just r) nothing = n (one-each (just p) (just r) nothing) tt
    by (just p) (just r) (just s) e = on (low-or-few p r s)
      where
      on : _ ⊎ _ → ⊥
      on (inl i) = k _ i e
      on (inr h) = n (tidy b (one-each (just p) (just r) (just s))) h (trans (tidy-rows b l (one-each (just p) (just r) (just s))) e)

  data Any : Set where
    by-two   : (c : Choice l b w v) → (new-answers c ≡ nothing → ⊥) → Any      -- CA37C's
    by-three : (q : Answers) → Does l b w v q → Any
    by-none  : Not-by-any l b w v → Any

  decide-any : Any
  decide-any = by (decide l b w v)
    where
    more : (w′ : Which) → w′ ≡ w → Not-by-two l b w v → Any
    more first  e n = by-none (two-do n (subst (λ w → place w ≤ 2) e tt))
    more second e n = by-none (two-do n (subst (λ w → place w ≤ 2) e tt))
    more third  e n = on (try (triples b))
      where
      on : Σ Answers (Does l b w v) ⊎ ((q : Answers) → q ∈ triples b → Does l b w v q → ⊥) → Any
      on (inl (q , d)) = by-three q d
      on (inr k)       = by-none (three-do n k)
    by : Choice l b w v → Any
    by (by-one p e)  = by-two (by-one p e) λ ()
    by (by-rows q d) = by-two (by-rows q d) λ ()
    by (neither n)   = more w refl n

------------------------------------------------------------------------
-- 3. For a user

answers-of : {l : Answers} {b : Nat} {w : Which} {v : Nat} → Any l b w v → Maybe Answers
answers-of (by-two c _)   = new-answers c
answers-of (by-three q _) = just q
answers-of (by-none _)    = nothing

ask-without : (s : Supply) (l : Answers) (w : Which) (v b t fuel : Nat) → Maybe (Outcome (Nat × Nat))
ask-without s l w v b t fuel = by (answers-of (decide-any l b w v))
  where
  by : Maybe Answers → Maybe (Outcome (Nat × Nat))
  by nothing  = nothing
  by (just q) = just (search fuel (names s b t (q ++ l)) (tree-at s b t))

Honest : (l : Answers) (w : Which) (v b t : Nat) → Maybe (Outcome (Nat × Nat)) → Set
Honest l w v b t (just o) = Of (seen t (without l b w v)) o
Honest l w v b t nothing  = Not-by-any l b w v

private
  Says-it : Answers → Nat → Which → Nat → Maybe Answers → Set
  Says-it l b w v (just q) = Does l b w v q
  Says-it l b w v nothing  = ⊤

  says-it : {l : Answers} {b : Nat} {w : Which} {v : Nat} (c : Choice l b w v) → Says-it l b w v (new-answers c)
  says-it {l} {b} {w} {v} (by-one (k , a) e) = one-before l v k a b w e
  says-it (by-rows q d)                      = d
  says-it (neither _)                        = tt

ask-right : (s : Supply) (l : Answers) (w : Which) (v b t fuel : Nat) → Honest l w v b t (ask-without s l w v b t fuel)
ask-right s l w v b t fuel with decide-any l b w v
... | by-three q d = subst (λ rs → Of (seen t rs) _) d (searched-rows (q ++ l) b t fuel s)
... | by-none n    = n
... | by-two c f with new-answers c in e
...   | just q  = subst (λ rs → Of (seen t rs) _) (subst (Says-it l b w v) e (says-it c)) (searched-rows (q ++ l) b t fuel s)
...   | nothing = ⊥-elim (f refl)

-- What CA37C could say is said as before, with the same outcome at every fuel.
as-before : (s : Supply) (l : Answers) (w : Which) (v b t fuel : Nat) → (Two.ask-without s l w v b t fuel ≡ nothing → ⊥) → ask-without s l w v b t fuel ≡ Two.ask-without s l w v b t fuel
as-before s l w v b t fuel n with decide l b w v
... | by-one p e  = refl
... | by-rows q d = refl
... | neither k   = ⊥-elim (n refl)
