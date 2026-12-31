{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36L, the theorem about reading and writing: after one entry the readers get exactly the ledger that CA35K's rule of six orders gives,
-- cell by cell and in the same order. So no fact about limits, payments or numbers has to be proved again. There is no condition
-- on the members: a question may even name one twice.

module CA36L.Same where

open import Kics.Base
open import Agda.Builtin.Nat using (_==_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import CA13D.Arithmetic using (choose)
open import CA13H.Language using (Var)
open import CA29D.Forest using (Family ; at)
open import CA30E.Grow using (same)
open import CA30R.Ledger
open import CA32P.Escape using (Order ; other-orders)
open import CA33F.Tail using (every ; ledger)
open import CA34K.Key using (before)
open import CA35K.Record using (store)
open import CA36L.Entries

private variable
  X Y : Set
  m n : Nat

private
  cong₂ : {A B C : Set} (f : A → B → C) {a b : A} {c d : B} → a ≡ b → c ≡ d → f a c ≡ f b d
  cong₂ f refl refl = refl

------------------------------------------------------------------------
-- 1. Families, place by place

at-placed : (f : Var n → X → Y) (F : Family X n) (i : Var n) → at (with-place f F) i ≡ f i (at F i)
at-placed {n = suc n} f (F , x) (inl _) = refl
at-placed {n = suc n} f (F , x) (inr i) = at-placed (λ i → f (inr i)) F i

at-changed : (f : X → X) (F : Family X n) (i j : Var n) → at (change f F i) j ≡ choose (same i j) (f (at F j)) (at F j)
at-changed {n = suc n} f (F , x) (inl _) (inl _) = refl
at-changed {n = suc n} f (F , x) (inl _) (inr j) = refl
at-changed {n = suc n} f (F , x) (inr i) (inl _) = refl
at-changed {n = suc n} f (F , x) (inr i) (inr j) = at-changed f F i j

everywhere : (F G : Family X n) → ((i : Var n) → at F i ≡ at G i) → F ≡ G
everywhere {n = zero}  _       _       h = refl
everywhere {n = suc n} (F , x) (G , y) h = cong₂ _,_ (everywhere F G (λ i → h (inr i))) (h (inl tt))

all-cells : (t u : Ledger n) → ((x y : Var n) → look t x y ≡ look u x y) → t ≡ u
all-cells t u h = everywhere t u (λ x → everywhere (at t x) (at u x) (h x))

private
  same-turned : (a b : Var n) → same a b ≡ same b a
  same-turned {suc n} (inl _) (inl _) = refl
  same-turned {suc n} (inl _) (inr _) = refl
  same-turned {suc n} (inr _) (inl _) = refl
  same-turned {suc n} (inr a) (inr b) = same-turned a b

  same-eq : (a b : Var n) → same a b ≡ true → a ≡ b
  same-eq {suc n} (inl _) (inl _) e = refl
  same-eq {suc n} (inl _) (inr _) ()
  same-eq {suc n} (inr _) (inl _) ()
  same-eq {suc n} (inr a) (inr b) e = cong inr (same-eq a b e)

------------------------------------------------------------------------
-- 2. Cells of the ledger that is read

-- The triples of one cell
got : Var n → Var n → List (Told n) → List (Var n × Nat)
got x y ts = in-cell y (in-row x ts)

look-seen : (ps : Ledger n) (ts : List (Told n)) (x y : Var n) → look (expanded ps ts) x y ≡ cell (low (look ps x y)) (high (look ps x y)) (got x y ts)
look-seen ps ts x y = trans (cong (λ row → at row y) (at-placed (λ x → read-row (in-row x ts)) ps x)) (at-placed (read-cell (in-row x ts)) (at ps x) y)

look-changed : (f : Cell n → Cell n) (t : Ledger n) (a b x y : Var n) → look (change-cell f t a b) x y ≡ choose (same a x) (choose (same b y) (f (look t x y)) (look t x y)) (look t x y)
look-changed f t a b x y = trans (cong (λ row → at row y) (at-changed (λ row → change f row b) t a x)) (by (same a x))
  where
  by : (p : Bool) → at (choose p (change f (at t x) b) (at t x)) y ≡ choose p (choose (same b y) (f (look t x y)) (look t x y)) (look t x y)
  by true  = at-changed f (at t x) b y
  by false = refl

if-both : {A : Set} → Bool → Bool → A → List A → List A
if-both p q t ts = choose p (choose q (t ∷ ts) ts) ts

got-more : (x y a b c : Var n) (v : Nat) (ts : List (Told n)) → got x y (((a , b , c) , v) ∷ ts) ≡ if-both (same x b) (same y c) (a , v) (got x y ts)
got-more x y a b c v ts = by (same x b)
  where
  by : (p : Bool) → in-cell y (choose p ((c , (a , v)) ∷ in-row x ts) (in-row x ts)) ≡ if-both p (same y c) (a , v) (got x y ts)
  by true  = refl
  by false = refl

------------------------------------------------------------------------
-- 3. One answer

one-stored : (ps : Ledger n) (ts : List (Told n)) (a b c : Var n) (v : Nat) → triple-solved (expanded ps ts) a b c v ≡ expanded ps (((a , b , c) , v) ∷ ts)
one-stored ps ts a b c v = all-cells _ _ λ x y →
  trans (look-changed _ (expanded ps ts) b c x y) (trans (by x y (same b x) (same c y) (same-turned x b) (same-turned y c)) (sym (look-seen ps (((a , b , c) , v) ∷ ts) x y)))
  where
  more : Cell _ → Cell _
  more p = cell (low p) (high p) ((a , v) ∷ thirds p)
  by : (x y : Var _) (p q : Bool) → same x b ≡ p → same y c ≡ q →
       choose p (choose q (more (look (expanded ps ts) x y)) (look (expanded ps ts) x y)) (look (expanded ps ts) x y) ≡ cell (low (look ps x y)) (high (look ps x y)) (got x y (((a , b , c) , v) ∷ ts))
  by x y p q e f = trans (inside p q (look-seen ps ts x y))
                         (cong (cell (low (look ps x y)) (high (look ps x y))) (sym (trans (got-more x y a b c v ts) (cong₂ (λ p q → if-both p q (a , v) (got x y ts)) e f))))
    where
    here : List (Var _ × Nat) → Cell _
    here = cell (low (look ps x y)) (high (look ps x y))
    inside : (p q : Bool) {w : Cell _} → w ≡ here (got x y ts) → choose p (choose q (more w) w) w ≡ here (if-both p q (a , v) (got x y ts))
    inside true  true  e = cong more e
    inside true  false e = e
    inside false _     e = e

pair-stored : (ps : Ledger n) (ts : List (Told n)) (a b : Var n) (v : Nat) → pair-solved (expanded ps ts) a b v ≡ expanded (pair-solved ps a b v) ts
pair-stored ps ts a b v = trans (cong (λ t → change-cell exact t b a) (once ps a b)) (once (change-cell exact ps a b) b a)
  where
  exact : Cell _ → Cell _
  exact c = cell v v (thirds c)
  once : (ps : Ledger _) (a b : Var _) → change-cell exact (expanded ps ts) a b ≡ expanded (change-cell exact ps a b) ts
  once ps a b = all-cells _ _ λ x y →
    trans (look-changed exact (expanded ps ts) a b x y) (trans (inside x y (same a x) (same b y) (look-seen ps ts x y)) (trans (cong (with-got x y) (sym (look-changed exact ps a b x y))) (sym (look-seen (change-cell exact ps a b) ts x y))))
    where
    with-got : (x y : Var _) → Cell _ → Cell _
    with-got x y c = cell (low c) (high c) (got x y ts)
    inside : (x y : Var _) (p q : Bool) {w : Cell _} → w ≡ with-got x y (look ps x y) →
             choose p (choose q (exact w) w) w ≡ with-got x y (choose p (choose q (exact (look ps x y)) (look ps x y)) (look ps x y))
    inside x y true  true  e = cong exact e
    inside x y true  false e = e
    inside x y false _     e = e

------------------------------------------------------------------------
-- 4. The order of the members doesn't matter.

record Alike-told (ts us : List (Told n)) : Set where
  constructor alike
  field
    cells : (x y : Var n) → got x y ts ≡ got x y us
open Alike-told

seen-alike : (ps : Ledger n) (ts us : List (Told n)) → Alike-told ts us → expanded ps ts ≡ expanded ps us
seen-alike ps ts us h = all-cells _ _ λ x y → trans (look-seen ps ts x y) (trans (cong (cell _ _) (cells h x y)) (sym (look-seen ps us x y)))

private
  behind : (e : Told n) {ts us : List (Told n)} → Alike-told ts us → Alike-told (e ∷ ts) (e ∷ us)
  behind ((a , b , c) , v) {ts} {us} h = alike λ x y → trans (got-more x y a b c v ts) (trans (cong (if-both (same x b) (same y c) (a , v)) (cells h x y)) (sym (got-more x y a b c v us)))

  _then_ : {ts us vs : List (Told n)} → Alike-told ts us → Alike-told us vs → Alike-told ts vs
  h then k = alike λ x y → trans (cells h x y) (cells k x y)

  -- Two orders that both are for one cell have the same third member.
  Fits : Order n → Order n → Set
  Fits {n} (a , b , c) (d , e , f) = (x y : Var n) → x ≡ b → y ≡ c → x ≡ e → y ≡ f → a ≡ d

  swapped : (o p : Order n) (v : Nat) (ts : List (Told n)) → Fits o p → Alike-told ((o , v) ∷ (p , v) ∷ ts) ((p , v) ∷ (o , v) ∷ ts)
  swapped (a , b , c) (d , e , f) v ts h = alike λ x y →
    trans (trans (got-more x y a b c v (((d , e , f) , v) ∷ ts)) (cong (if-both (same x b) (same y c) (a , v)) (got-more x y d e f v ts)))
          (trans (by x y (same x b) (same y c) (same x e) (same y f) refl refl refl refl)
                 (sym (trans (got-more x y d e f v (((a , b , c) , v) ∷ ts)) (cong (if-both (same x e) (same y f) (d , v)) (got-more x y a b c v ts)))))
    where
    by : (x y : Var _) (p q r s : Bool) → same x b ≡ p → same y c ≡ q → same x e ≡ r → same y f ≡ s → if-both p q (a , v) (if-both r s (d , v) (got x y ts)) ≡ if-both r s (d , v) (if-both p q (a , v) (got x y ts))
    by x y true  true  true  true  i j k l = cong (λ (a , d) → (a , v) ∷ (d , v) ∷ got x y ts) (cong₂ _,_ is (sym is))
      where
      is = h x y (same-eq x b i) (same-eq y c j) (same-eq x e k) (same-eq y f l)
    by x y true  true  true  false _ _ _ _ = refl
    by x y true  true  false _     _ _ _ _ = refl
    by x y true  false true  true  _ _ _ _ = refl
    by x y true  false true  false _ _ _ _ = refl
    by x y true  false false _     _ _ _ _ = refl
    by x y false _     true  true  _ _ _ _ = refl
    by x y false _     true  false _ _ _ _ = refl
    by x y false _     false _     _ _ _ _ = refl

  -- Two neighbours each
  blocks : (o p q r : Order n) (v : Nat) (ts : List (Told n)) → Fits o q → Fits o r → Fits p q → Fits p r →
           Alike-told ((o , v) ∷ (p , v) ∷ (q , v) ∷ (r , v) ∷ ts) ((q , v) ∷ (r , v) ∷ (o , v) ∷ (p , v) ∷ ts)
  blocks o p q r v ts oq or pq pr = behind (o , v) (swapped p q v _ pq) then (swapped o q v _ oq then (behind (q , v) (behind (o , v) (swapped p r v ts pr)) then behind (q , v) (swapped o r v _ or)))

  first-two : (a b c : Var n) (v : Nat) (ts : List (Told n)) → Alike-told (six ((b , a , c) , v) ts) (six ((a , b , c) , v) ts)
  first-two a b c v ts =
    swapped (c , a , b) (c , b , a) v _ (λ _ _ _ _ _ _ → refl) then
    behind ((c , b , a) , v) (behind ((c , a , b) , v) (blocks (a , c , b) (a , b , c) (b , c , a) (b , a , c) v ts
      (λ _ _ _ p _ q → trans (sym q) p)
      (λ _ _ p q r s → trans (sym r) (trans p (trans (sym s) q)))
      (λ _ _ p q r s → trans (sym s) (trans q (trans (sym r) p)))
      (λ _ _ p _ q _ → trans (sym q) p)))

  last-two : (a b c : Var n) (v : Nat) (ts : List (Told n)) → Alike-told (six ((a , c , b) , v) ts) (six ((a , b , c) , v) ts)
  last-two a b c v ts =
    blocks (b , c , a) (b , a , c) (c , b , a) (c , a , b) v _
      (λ _ _ p _ q _ → trans (sym q) p)
      (λ _ _ p q r s → trans (sym s) (trans q (trans (sym r) p)))
      (λ _ _ p q r s → trans (sym r) (trans p (trans (sym s) q)))
      (λ _ _ _ p _ q → trans (sym q) p) then
    behind ((c , b , a) , v) (behind ((c , a , b) , v) (behind ((b , c , a) , v) (behind ((b , a , c) , v) (swapped (a , b , c) (a , c , b) v ts (λ _ _ _ _ _ _ → refl)))))

-- The members in order give the same cells.
order-is-free : (o : Order n) (v : Nat) (ts : List (Told n)) → Alike-told (six (in-order o , v) ts) (six (o , v) ts)
order-is-free (a , b , c) v ts = by (before b c)
  where
  put-in : (a b c : Var _) → Alike-told (six (put a (b , c) , v) ts) (six ((a , b , c) , v) ts)
  put-in a b c = by-first (before a b)
    where
    by-last : (d : Bool) → Alike-told (six ((b , choose d (a , c) (c , a)) , v) ts) (six ((b , a , c) , v) ts)
    by-last true  = alike λ _ _ → refl
    by-last false     = last-two b a c v ts
    by-first : (d : Bool) → Alike-told (six (choose d (a , b , c) (b , two a c) , v) ts) (six ((a , b , c) , v) ts)
    by-first true  = alike λ _ _ → refl
    by-first false     = by-last (before a c) then first-two a b c v ts
  by : (d : Bool) → Alike-told (six (put a (choose d (b , c) (c , b)) , v) ts) (six ((a , b , c) , v) ts)
  by true  = put-in a b c
  by false = put-in a c b then last-two a b c v ts

------------------------------------------------------------------------
-- 5. CA35K's rule

six-stored : (ps : Ledger n) (ts : List (Told n)) (a b c : Var n) (v : Nat) → store (expanded ps ts) v ((a , b , c) ∷ other-orders a b c) ≡ expanded ps (six ((a , b , c) , v) ts)
six-stored ps ts a b c v = all-of ((a , b , c) ∷ other-orders a b c) ts
  where
  turned-onto : List (Order _) → List (Told _) → List (Told _)
  turned-onto []       ts = ts
  turned-onto (o ∷ os) ts = turned-onto os ((o , v) ∷ ts)
  all-of : (os : List (Order _)) (ts : List (Told _)) → store (expanded ps ts) v os ≡ expanded ps (turned-onto os ts)
  all-of []                   ts = refl
  all-of ((a , b , c) ∷ os) ts = trans (cong (λ t → store t v os) (one-stored ps ts a b c v)) (all-of os (((a , b , c) , v) ∷ ts))

one-entry : (ps : Ledger n) (es : List (Told n)) (a b c : Var n) (v : Nat) →
            expanded ps (all-six ((in-order (a , b , c) , v) ∷ es)) ≡ store (expanded ps (all-six es)) v ((a , b , c) ∷ other-orders a b c)
one-entry ps es a b c v = trans (seen-alike ps (six (in-order (a , b , c) , v) (all-six es)) (six ((a , b , c) , v) (all-six es)) (order-is-free (a , b , c) v (all-six es))) (sym (six-stored ps (all-six es) a b c v))

------------------------------------------------------------------------
-- 6. The numbers read the same.

number-same : (a b : Var n) → (name-number a == name-number b) ≡ same a b
number-same {suc n} (inl _) (inl _) = refl
number-same {suc n} (inl _) (inr _) = refl
number-same {suc n} (inr _) (inl _) = refl
number-same {suc n} (inr a) (inr b) = number-same a b

private
  at-numbered : (f : Nat → X → Y) (F : Family X n) (i : Var n) → at (with-number f F) i ≡ f (name-number i) (at F i)
  at-numbered {n = suc n} f (F , x) (inl _) = refl
  at-numbered {n = suc n} f (F , x) (inr i) = at-numbered (λ k → f (suc k)) F i

  module _ (x y : Var n) where
    -- A row with numbers gives this cell as the entries do.
    record Reads (row : List (Nat × (Var n × Nat))) (ts : List (Told n)) : Set where
      constructor reads
      field
        alike-read : cell-of (name-number y) row ≡ got x y ts
    open Reads

    one-more : (a b c : Var n) (v : Nat) {row : List (Nat × (Var n × Nat))} {ts : List (Told n)} → Reads row ts → Reads (also (name-number x == name-number b) (name-number c , (a , v)) row) (((a , b , c) , v) ∷ ts)
    one-more a b c v {row} {ts} (reads h) = reads (trans (by (name-number x == name-number b))
        (trans (cong₂ (λ p q → if-both p q (a , v) (got x y ts)) (number-same x b) (number-same y c)) (sym (got-more x y a b c v ts))))
      where
      by : (p : Bool) → cell-of (name-number y) (also p (name-number c , (a , v)) row) ≡ if-both p (name-number y == name-number c) (a , v) (got x y ts)
      by true  = cong (λ ts → choose (name-number y == name-number c) ((a , v) ∷ ts) ts) h
      by false = h

    whole-row : (a b c : Var n) (v : Nat) (p q r : Bool) (row : List (Nat × (Var n × Nat))) →
                for-row ((a , b , c) , v) (name-numbers (a , b , c)) p q r row ≡
                also q (name-number a , (c , v)) (also p (name-number b , (c , v)) (also r (name-number a , (b , v)) (also p (name-number c , (b , v)) (also r (name-number b , (a , v)) (also q (name-number c , (a , v)) row)))))
    whole-row a b c v false false false row = refl
    whole-row a b c v false false true  row = refl
    whole-row a b c v false true  r     row = refl
    whole-row a b c v true  q     r     row = refl

    rows-read : (es : List (Filed n)) → Reads (row-of (name-number x) es) (all-six (every told es))
    rows-read []                                   = reads refl
    rows-read (filed ((a , b , c) , v) _ refl ∷ es) =
      subst (λ row → Reads row (six ((a , b , c) , v) (all-six (every told es)))) (sym (whole-row a b c v (name-number x == name-number a) (name-number x == name-number b) (name-number x == name-number c) (row-of (name-number x) es)))
        (one-more c b a v (one-more c a b v (one-more b c a v (one-more b a c v (one-more a c b v (one-more a b c v (rows-read es)))))))

read-same : (ps : Ledger n) (es : List (Filed n)) → read-out ps es ≡ expanded ps (all-six (every told es))
read-same ps es = all-cells _ _ λ x y →
  trans (trans (cong (λ row → at row y) (at-numbered (λ x → quick-row (row-of x es)) ps x)) (at-numbered (quick-cell (row-of (name-number x) es)) (at ps x) y))
        (trans (cong (cell _ _) (Reads.alike-read (rows-read x y es))) (sym (look-seen ps (all-six (every told es)) x y)))

seen-is : (s : Slim n) → ledger (seen s) ≡ expanded (pairs s) (all-six (entries s))
seen-is s = read-same (pairs s) (stored s)

told-filed : (es : List (Told n)) → every told (every file es) ≡ es
told-filed []       = refl
told-filed (e ∷ es) = cong (e ∷_) (told-filed es)

filed-told : (es : List (Filed n)) → every file (every told es) ≡ es
filed-told []                  = refl
filed-told (filed e _ refl ∷ es) = cong (file e ∷_) (filed-told es)

-- So the readers see each answer as they would see CA30R's for a pair, and CA35K's for a triple.
pair-seen : (s : Slim n) (a b : Var n) (v : Nat) → ledger (seen (answer-pair s a b v)) ≡ pair-solved (ledger (seen s)) a b v
pair-seen s a b v = trans (seen-is (answer-pair s a b v)) (trans (sym (pair-stored (pairs s) (all-six (entries s)) a b v)) (cong (λ t → pair-solved t a b v) (sym (seen-is s))))

triple-seen : (s : Slim n) (a b c : Var n) (v r i : Nat) → ledger (seen (answer-triple s (a , b , c) v r i)) ≡ store (ledger (seen s)) v ((a , b , c) ∷ other-orders a b c)
triple-seen s a b c v r i = trans (seen-is (answer-triple s (a , b , c) v r i)) (trans (one-entry (pairs s) (entries s) a b c v) (cong (λ t → store t v ((a , b , c) ∷ other-orders a b c)) (sym (seen-is s))))
