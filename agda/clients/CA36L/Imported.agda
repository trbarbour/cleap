{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36L, the theorems about answers from outside.
--
-- * What an imported ledger tells of three members is what the older one had stored under any of their orders. Nothing is lost, and nothing is added.
-- * No two entries have the same members.
-- * If an import is refused, the older ledger really holds two different counts for one triple. If it holds none, the import isn't refused.
-- * An answer that is written is seen exactly as CA35K's rule of six orders would show it.

module CA36L.Imported where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import CA13D.Arithmetic using (choose)
open import CA13H.Language using (Var ; _⇔_)
open import CA29D.Forest using (Family ; at)
open import CA30E.Grow using (each ; same)
open import CA30E.Orders using (at-each)
open import CA30R.Ledger
open import CA30R.Spend using (triple)
open import CA31E.Once using (Alike)
open import CA31E.Resume using (answered ; is-third)
open import CA32P.Escape using (Order ; other-orders)
open import CA34K.Key using (before ; key ; insert ; insert-swap ; alike-same-key)
open import CA34K.Once using (Each ; Different)
open import CA35K.Record using (store)
open import CA33F.Tail using (ledger)
open import CA33F.Tail using (every)
open import CA36L.Entries
open import CA36L.Import
open import CA36L.Same

private variable
  A : Set
  k m n : Nat

------------------------------------------------------------------------
-- 1. The members in order are CA34K's key.

key-of : Order n → List (Var n)
key-of (a , b , c) = key (triple a b c)

listed : Order n → List (Var n)
listed (a , b , c) = a ∷ b ∷ c ∷ []

in-order-key : (o : Order n) → listed (in-order o) ≡ key-of o
in-order-key (a , b , c) = by (before b c)
  where
  put-in : (b c : Var _) → listed (put a (b , c)) ≡ insert a (b ∷ c ∷ [])
  put-in b c = first (before a b)
    where
    last : (d : Bool) → listed (b , choose d (a , c) (c , a)) ≡ b ∷ choose d (a ∷ c ∷ []) (c ∷ a ∷ [])
    last true  = refl
    last false = refl
    first : (d : Bool) → listed (choose d (a , b , c) (b , two a c)) ≡ choose d (a ∷ b ∷ c ∷ []) (b ∷ insert a (c ∷ []))
    first true  = refl
    first false = last (before a c)
  by : (d : Bool) → listed (put a (choose d (b , c) (c , b))) ≡ insert a (choose d (b ∷ c ∷ []) (c ∷ b ∷ []))
  by true  = put-in b c
  by false = put-in c b

private
  members : List A → A → A
  members []      z = z
  members (x ∷ _) _ = x

  behind-first : List A → List A
  behind-first []       = []
  behind-first (_ ∷ xs) = xs

  unlisted : (o p : Order n) → listed o ≡ listed p → o ≡ p
  unlisted (a , b , c) (d , e , f) h = three (cong (λ l → members l a) h) (cong (λ l → members (behind-first l) a) h) (cong (λ l → members (behind-first (behind-first l)) a) h)
    where
    three : {a b c d e f : Var _} → a ≡ d → b ≡ e → c ≡ f → (a , b , c) ≡ (d , e , f)
    three refl refl refl = refl

-- Two orders are put in the same order just if they have the same key.
same-name : (o p : Order n) → (in-order o ≡ in-order p) ⇔ (key-of o ≡ key-of p)
same-name o p = (λ e → trans (sym (in-order-key o)) (trans (cong listed e) (in-order-key p)))
              , (λ e → unlisted (in-order o) (in-order p) (trans (in-order-key o) (trans e (sym (in-order-key p)))))

------------------------------------------------------------------------
-- 2. Entering a list

private
  same-self : (a : Var n) → same a a ≡ true
  same-self {suc n} (inl _) = refl
  same-self {suc n} (inr a) = same-self a

  same-eq : (a b : Var n) → same a b ≡ true → a ≡ b
  same-eq {suc n} (inl _) (inl _) e = refl
  same-eq {suc n} (inl _) (inr _) ()
  same-eq {suc n} (inr _) (inl _) ()
  same-eq {suc n} (inr a) (inr b) e = cong inr (same-eq a b e)

  all-three : (p q r : Bool) → choose p (choose q r false) false ≡ true → (p ≡ true) × ((q ≡ true) × (r ≡ true))
  all-three true  true  r e = refl , refl , e
  all-three true  false r ()
  all-three false q     r ()

  order-eq : (o p : Order n) → same-order o p ≡ true → o ≡ p
  order-eq (a , b , c) (d , e , f) h = let p , q , r = all-three (same a d) (same b e) (same c f) h in unlisted _ _ (three (same-eq a d p) (same-eq b e q) (same-eq c f r))
    where
    three : {a b c d e f : Var _} → a ≡ d → b ≡ e → c ≡ f → listed (a , b , c) ≡ listed (d , e , f)
    three refl refl refl = refl

  order-self : (o : Order n) → same-order o o ≡ true
  order-self (a , b , c) = trans (cong (λ p → choose p (choose (same b b) (same c c) false) false) (same-self a)) (trans (cong (λ p → choose p (same c c) false) (same-self b)) (same-self c))

  count-eq : (k l : Nat) → same-count k l ≡ true → k ≡ l
  count-eq zero    zero    e = refl
  count-eq zero    (suc _) ()
  count-eq (suc _) zero    ()
  count-eq (suc k) (suc l) e = cong suc (count-eq k l e)

  count-self : (k : Nat) → same-count k k ≡ true
  count-self zero    = refl
  count-self (suc k) = count-self k

  differ : {A : Set} → true ≡ false → A
  differ ()

  none : {A B : Set} {x : A} → nothing ≡ just x → B
  none ()

  from-just : A → Maybe A → A
  from-just a nothing  = a
  from-just _ (just a) = a

  found-there : (o : Order n) (es : List (Told n)) (w : Nat) → found o es ≡ just w → (o , w) ∈ es
  found-there o []             w ()
  found-there o ((p , v) ∷ es) w e = by (same-order o p) refl e
    where
    by : (b : Bool) → same-order o p ≡ b → choose b (just v) (found o es) ≡ just w → (o , w) ∈ ((p , v) ∷ es)
    by true  s f = inl (trans (cong (_, v) (sym (order-eq o p s))) (cong (o ,_) (cong (from-just v) f)))
    by false s f = inr (found-there o es w f)

  not-there : (o : Order n) (es : List (Told n)) → found o es ≡ nothing → Each (λ e → fst e ≡ o → ⊥) es
  not-there o []             e = tt
  not-there o ((p , v) ∷ es) e = by (same-order o p) refl e
    where
    by : (b : Bool) → same-order o p ≡ b → choose b (just v) (found o es) ≡ nothing → Each (λ e → fst e ≡ o → ⊥) ((p , v) ∷ es)
    by true  s f = none (sym f)
    by false s f = (λ i → differ (trans (sym (order-self o)) (trans (cong (same-order o) (sym i)) s))) , not-there o es f

-- An answer that was given, for this triple in whatever order
Given : List (Told n) → Order n → Nat → Set
Given {n} ts o v = Σ (Order n) λ p → ((p , v) ∈ ts) × (in-order p ≡ o)

record Right-entries (ts es : List (Told n)) : Set where
  constructor right-entries
  field
    none-lost  : (o : Order n) (v : Nat) → (o , v) ∈ ts → (in-order o , v) ∈ es
    none-added : (o : Order n) (v : Nat) → (o , v) ∈ es → Given ts o v
    once       : Different (λ e f → fst e ≡ fst f) es
open Right-entries public

Right-answer : List (Told n) → Entered n → Set
Right-answer ts (entered es)  = Right-entries ts es
Right-answer ts (clash o v w) = (v ≡ w → ⊥) × (Given ts o v × Given ts o w)

private
  later : {ts : List (Told n)} {o : Order n} {v : Nat} (e : Told n) → Given ts o v → Given (e ∷ ts) o v
  later e (p , m , i) = p , inr m , i

enter-right : (e : Told n) (ts es : List (Told n)) → Right-entries ts es → Right-answer (e ∷ ts) (enter e es)
enter-right (o , v) ts es h = by (found (in-order o) es) refl
  where
  by : (f : Maybe Nat) → found (in-order o) es ≡ f → Right-answer ((o , v) ∷ ts) (enter-with (in-order o) v es f)
  by nothing f = right-entries lost added (not-there (in-order o) es f , once h)
    where
    lost : (p : Order _) (w : Nat) → (p , w) ∈ ((o , v) ∷ ts) → (in-order p , w) ∈ ((in-order o , v) ∷ es)
    lost p w (inl i) = inl (cong (λ (o , v) → in-order o , v) i)
    lost p w (inr m) = inr (none-lost h p w m)
    added : (p : Order _) (w : Nat) → (p , w) ∈ ((in-order o , v) ∷ es) → Given ((o , v) ∷ ts) p w
    added p w (inl i) = o , inl (cong (o ,_) (cong snd i)) , cong fst i
    added p w (inr m) = later (o , v) (none-added h p w m)
  by (just w) f = same-or-not (same-count v w) refl
    where
    there : (in-order o , w) ∈ es
    there = found-there (in-order o) es w f
    same-or-not : (b : Bool) → same-count v w ≡ b → Right-answer ((o , v) ∷ ts) (choose b (entered es) (clash (in-order o) v w))
    same-or-not true  s = right-entries lost (λ p u m → later (o , v) (none-added h p u m)) (once h)
      where
      lost : (p : Order _) (u : Nat) → (p , u) ∈ ((o , v) ∷ ts) → (in-order p , u) ∈ es
      lost p u (inl i) = subst (λ e → (in-order (fst e) , snd e) ∈ es) (trans (cong (o ,_) (sym (count-eq v w s))) i) there
      lost p u (inr m) = none-lost h p u m
    same-or-not false s = (λ i → differ (trans (sym (count-self v)) (trans (cong (same-count v) i) s))) , ((o , inl refl , refl) , later (o , v) (none-added h (in-order o) w there))

enter-all-right : (ts : List (Told n)) → Right-answer ts (enter-all ts)
enter-all-right []       = right-entries (λ _ _ ()) (λ _ _ ()) tt
enter-all-right (e ∷ ts) = by (enter-all ts) (enter-all-right ts)
  where
  by : (r : Entered _) → Right-answer ts r → Right-answer (e ∷ ts) (and-this e r)
  by (entered es)  h             = enter-right e ts es h
  by (clash o v w) (n , p , q) = n , later e p , later e q

------------------------------------------------------------------------
-- 3. What a ledger has stored is in its list, each at its place.

-- In this ledger the triple a, b, c has the count v under just this order.
Stored : Ledger n → Order n → Nat → Set
Stored t (a , b , c) v = (a , v) ∈ thirds (look t b c)

private
  cell-in : (b c a : Var n) (v : Nat) (ts : List (Var n × Nat)) {rest : List (Told n)} → (a , v) ∈ ts → ((a , b , c) , v) ∈ of-cell b c ts rest
  cell-in b c a v (_ ∷ ts) (inl e) = inl (cong (λ (a , v) → (a , b , c) , v) e)
  cell-in b c a v (_ ∷ ts) (inr m) = inr (cell-in b c a v ts m)

  cell-rest : (b c : Var n) (ts : List (Var n × Nat)) {rest : List (Told n)} {x : Told n} → x ∈ rest → x ∈ of-cell b c ts rest
  cell-rest b c []       m = m
  cell-rest b c (_ ∷ ts) m = inr (cell-rest b c ts m)

  -- At its own place, or behind
  cell-out : (b c : Var n) (ts : List (Var n × Nat)) {rest : List (Told n)} (x : Told n) → x ∈ of-cell b c ts rest → (Σ (Var n × Nat) λ (a , v) → ((a , v) ∈ ts) × (((a , b , c) , v) ≡ x)) ⊎ (x ∈ rest)
  cell-out b c []             x m       = inr m
  cell-out b c ((a , v) ∷ ts) x (inl e) = inl ((a , v) , inl refl , e)
  cell-out b c ((a , v) ∷ ts) x (inr m) = by (cell-out b c ts x m)
    where
    by : _ → _
    by (inl (p , m , e)) = inl (p , inr m , e)
    by (inr m)           = inr m

  row-in : (b : Var n) (names : Var m → Var n) (cs : Family (Cell n) m) (i : Var m) (a : Var n) (v : Nat) {rest : List (Told n)} → (a , v) ∈ thirds (at cs i) → ((a , b , names i) , v) ∈ of-row b names cs rest
  row-in {m = suc m} b names (cs , c) (inl _) a v h = cell-in b (names (inl tt)) a v (thirds c) h
  row-in {m = suc m} b names (cs , c) (inr i) a v h = cell-rest b (names (inl tt)) (thirds c) (row-in b (λ i → names (inr i)) cs i a v h)

  row-rest : (b : Var n) (names : Var m → Var n) (cs : Family (Cell n) m) {rest : List (Told n)} {x : Told n} → x ∈ rest → x ∈ of-row b names cs rest
  row-rest {m = zero}  b names _        h = h
  row-rest {m = suc m} b names (cs , c) h = cell-rest b (names (inl tt)) (thirds c) (row-rest b (λ i → names (inr i)) cs h)

  In-row : (Var n) → (Var m → Var n) → Family (Cell n) m → Told n → Set
  In-row {n} {m} b names cs x = Σ (Var m × (Var n × Nat)) λ (i , (a , v)) → ((a , v) ∈ thirds (at cs i)) × (((a , b , names i) , v) ≡ x)

  row-out : (b : Var n) (names : Var m → Var n) (cs : Family (Cell n) m) {rest : List (Told n)} (x : Told n) → x ∈ of-row b names cs rest → In-row b names cs x ⊎ (x ∈ rest)
  row-out {m = zero}  b names _        x h = inr h
  row-out {m = suc m} b names (cs , c) x h = by (cell-out b (names (inl tt)) (thirds c) x h)
    where
    behind : _ → In-row b names (cs , c) x ⊎ _
    behind (inl ((i , p) , m , e)) = inl ((inr i , p) , m , e)
    behind (inr m)                 = inr m
    by : _ → In-row b names (cs , c) x ⊎ _
    by (inl (p , m , e)) = inl ((inl tt , p) , m , e)
    by (inr m)           = behind (row-out b (λ i → names (inr i)) cs x m)

  rows-in : (names : Var m → Var n) (rs : Family (Family (Cell n) n) m) (i : Var m) (c a : Var n) (v : Nat) → (a , v) ∈ thirds (at (at rs i) c) → ((a , names i , c) , v) ∈ of-rows names rs
  rows-in {m = suc m} names (rs , r) (inl _) c a v h = row-in (names (inl tt)) (λ c → c) r c a v h
  rows-in {m = suc m} names (rs , r) (inr i) c a v h = row-rest (names (inl tt)) (λ c → c) r (rows-in (λ i → names (inr i)) rs i c a v h)

  rows-out : (names : Var m → Var n) (rs : Family (Family (Cell n) n) m) (x : Told n) → x ∈ of-rows names rs →
             Σ (Var m × (Var n × (Var n × Nat))) λ (i , (c , (a , v))) → ((a , v) ∈ thirds (at (at rs i) c)) × (((a , names i , c) , v) ≡ x)
  rows-out {m = suc m} names (rs , r) x h = by (row-out (names (inl tt)) (λ c → c) r x h)
    where
    by : _ → _
    by (inl ((c , p) , m , e)) = (inl tt , c , p) , m , e
    by (inr m) with rows-out (λ i → names (inr i)) rs x m
    ... | (i , q) , m′ , e = (inr i , q) , m′ , e

in-the-list : (t : Ledger n) (o : Order n) (v : Nat) → Stored t o v → (o , v) ∈ stored-in t
in-the-list t (a , b , c) v h = rows-in (λ b → b) t b c a v h

from-the-list : (t : Ledger n) (o : Order n) (v : Nat) → (o , v) ∈ stored-in t → Stored t o v
from-the-list t o v h = let _ , m , e = rows-out (λ b → b) t (o , v) h in subst (λ ((a , b , c) , v) → (a , v) ∈ thirds (look t b c)) e m

------------------------------------------------------------------------
-- 4. What the readers see of the entries

private
  got-in : (a b c : Var n) (v : Nat) (ts : List (Told n)) → ((a , b , c) , v) ∈ ts → (a , v) ∈ got b c ts
  got-in a b c v (((d , e , f) , w) ∷ ts) h = subst ((a , v) ∈_) (sym (got-more b c d e f w ts)) (by h)
    where
    own : (p q : Bool) → p ≡ true → q ≡ true → (a , v) ∈ if-both p q (a , v) (got b c ts)
    own true  true  _ _ = inl refl
    own true  false _ ()
    own false q     () _
    others : (p q : Bool) → (a , v) ∈ got b c ts → (a , v) ∈ if-both p q (d , w) (got b c ts)
    others true  true  m = inr m
    others true  false m = m
    others false q     m = m
    by : ((d , e , f) , w) ≡ ((a , b , c) , v) ⊎ (((a , b , c) , v) ∈ ts) → (a , v) ∈ if-both (same b e) (same c f) (d , w) (got b c ts)
    by (inl i) = subst (λ ((d , e , f) , w) → (a , v) ∈ if-both (same b e) (same c f) (d , w) (got b c ts)) (sym i) (own (same b b) (same c c) (same-self b) (same-self c))
    by (inr m) = others (same b e) (same c f) (got-in a b c v ts m)

  got-out : (a b c : Var n) (v : Nat) (ts : List (Told n)) → (a , v) ∈ got b c ts → ((a , b , c) , v) ∈ ts
  got-out a b c v (((d , e , f) , w) ∷ ts) h = by (same b e) (same c f) refl refl (subst ((a , v) ∈_) (got-more b c d e f w ts) h)
    where
    all-equal : {d e f : Var _} {w : Nat} → (d , w) ≡ (a , v) → b ≡ e → c ≡ f → ((d , e , f) , w) ≡ ((a , b , c) , v)
    all-equal i j k = trans (cong (λ (d , w) → (d , _ , _) , w) i) (trans (cong (λ e → (a , e , _) , v) (sym j)) (cong (λ f → (a , b , f) , v) (sym k)))
    by : (p q : Bool) → same b e ≡ p → same c f ≡ q → (a , v) ∈ if-both p q (d , w) (got b c ts) → ((a , b , c) , v) ∈ (((d , e , f) , w) ∷ ts)
    by true  true  i j (inl k) = inl (all-equal k (same-eq b e i) (same-eq c f j))
    by true  true  i j (inr m) = inr (got-out a b c v ts m)
    by true  false i j m       = inr (got-out a b c v ts m)
    by false q     i j m       = inr (got-out a b c v ts m)

  -- One of the six, or behind them
  one-of-six : (o p : Order n) (v w : Nat) (ts : List (Told n)) → (p , w) ∈ six (o , v) ts → ((key-of p ≡ key-of o) × (v ≡ w)) ⊎ ((p , w) ∈ ts)
  one-of-six (a , b , c) p v w ts = λ
    { (inl e)                                     → of (c , b , a) (inr (inr (inr (inr (inr refl))))) e
    ; (inr (inl e))                               → of (c , a , b) (inr (inr (inr (inl refl)))) e
    ; (inr (inr (inl e)))                         → of (b , c , a) (inr (inr (inr (inr (inl refl))))) e
    ; (inr (inr (inr (inl e))))                   → of (b , a , c) (inr (inr (inl refl))) e
    ; (inr (inr (inr (inr (inl e)))))             → of (a , c , b) (inr (inl refl)) e
    ; (inr (inr (inr (inr (inr (inl e))))))       → of (a , b , c) (inl refl) e
    ; (inr (inr (inr (inr (inr (inr m))))))       → inr m }
    where
    of : (q : Order _) → Alike (triple (fst q) (fst (snd q)) (snd (snd q))) (triple a b c) → (q , v) ≡ (p , w) → ((key-of p ≡ key-of (a , b , c)) × (v ≡ w)) ⊎ ((p , w) ∈ ts)
    of q h e = inl (trans (cong (λ x → key-of (fst x)) (sym e)) (alike-same-key (triple (fst q) (fst (snd q)) (snd (snd q))) (triple a b c) h) , cong snd e)

  entry-seen : (a b c : Var n) (v : Nat) (es : List (Told n)) → (in-order (a , b , c) , v) ∈ es → (a , v) ∈ got b c (all-six es)
  entry-seen a b c v (e ∷ es) (inl i) =
    subst (λ e → (a , v) ∈ got b c (six e (all-six es))) (sym i)
      (subst ((a , v) ∈_) (sym (Alike-told.cells (order-is-free (a , b , c) v (all-six es)) b c)) (got-in a b c v (six ((a , b , c) , v) (all-six es)) (inr (inr (inr (inr (inr (inl refl))))))))
  entry-seen a b c v (e ∷ es) (inr m) = got-in a b c v (six e (all-six es)) (inr (inr (inr (inr (inr (inr (got-out a b c v (all-six es) (entry-seen a b c v es m))))))))

  seen-entry : (o : Order n) (v : Nat) (es : List (Told n)) → (o , v) ∈ all-six es → Σ (Order n) λ p → ((p , v) ∈ es) × (key-of o ≡ key-of p)
  seen-entry o v ((p , w) ∷ es) h = by (one-of-six p o w v (all-six es) h)
    where
    by : _ → _
    by (inl (k , e)) = p , inl (cong (p ,_) e) , k
    by (inr m)       = let q , n , k = seen-entry o v es m in q , inr n , k

  thirds-seen : (ps : Ledger n) (es : List (Told n)) (b c : Var n) → thirds (look (expanded ps (all-six es)) b c) ≡ got b c (all-six es)
  thirds-seen ps es b c = cong thirds (look-seen ps (all-six es) b c)

------------------------------------------------------------------------
-- 5. The import

-- Three members have this count in the older ledger, under some order.
Known-as : Ledger n → Order n → Nat → Set
Known-as {n} t o v = Σ (Order n) λ p → Stored t p v × (key-of p ≡ key-of o)

record Same-answers (t : Ledger n) (s : Slim n) : Set where
  constructor same-answers
  field
    lows      : (b c : Var n) → low (look (ledger (seen s)) b c) ≡ low (look t b c)
    highs     : (b c : Var n) → high (look (ledger (seen s)) b c) ≡ high (look t b c)
    all-there : (o : Order n) (v : Nat) → Known-as t o v → Stored (ledger (seen s)) o v         -- under all orders
    no-other  : (o : Order n) (v : Nat) → Stored (ledger (seen s)) o v → Known-as t o v
    each-once : Different (λ e f → fst e ≡ fst f) (entries s)
open Same-answers public

Right-import : Ledger n → Imported n → Set
Right-import t (imported s)    = Same-answers t s
Right-import t (refused o v w) = (v ≡ w → ⊥) × (Known-as t o v × Known-as t o w)

private
  -- Putting them in order keeps the key.
  in-order-keeps : (o : Order n) → key-of (in-order o) ≡ key-of o
  in-order-keeps (a , b , c) = trans (put-keeps (two b c)) (cong (insert a) (two-keeps b c))
    where
    two-keeps : (b c : Var _) → insert (fst (two b c)) (insert (snd (two b c)) []) ≡ insert b (insert c [])
    two-keeps b c = by (before b c)
      where
      by : (d : Bool) → insert (fst (choose d (b , c) (c , b))) (insert (snd (choose d (b , c) (c , b))) []) ≡ insert b (insert c [])
      by true  = refl
      by false = insert-swap c b []
    put-keeps : (p : Var _ × Var _) → key-of (put a p) ≡ insert a (insert (fst p) (insert (snd p) []))
    put-keeps (b , c) = by (before a b)
      where
      by : (d : Bool) → key-of (choose d (a , b , c) (b , two a c)) ≡ insert a (insert b (insert c []))
      by true  = refl
      by false = trans (cong (insert b) (two-keeps a c)) (insert-swap b a (insert c []))

import-right : (t : Ledger n) (r i : Nat) → Right-import t (import-ledger t r i)
import-right t r i = by (enter-all (stored-in t)) (enter-all-right (stored-in t))
  where
  given : (o : Order _) (v : Nat) → Given (stored-in t) o v → Known-as t o v
  given o v (p , m , e) = p , from-the-list t p v m , trans (sym (in-order-keeps p)) (cong key-of e)
  by : (e : Entered _) → Right-answer (stored-in t) e → Right-import t (from-entered t r i e)
  by (clash o v w) (n , p , q) = n , given o v p , given o w q
  by (entered es)  h = same-answers (λ b c → trans (cong (λ l → low (look l b c)) is) (cong low (cell-is b c))) (λ b c → trans (cong (λ l → high (look l b c)) is) (cong high (cell-is b c)))
                                    (λ o v k → subst (λ l → Stored l o v) (sym is) (there o v k)) (λ o v m → no-more o v (subst (λ l → Stored l o v) is m))
                                    (subst (Different (λ e f → fst e ≡ fst f)) (sym (told-filed es)) (once h))
    where
    ps = only-pairs t
    is : read-out ps (every file es) ≡ expanded ps (all-six es)
    is = trans (read-same ps (every file es)) (cong (λ es → expanded ps (all-six es)) (told-filed es))
    pairs-of : (b c : Var _) → look ps b c ≡ cell (low (look t b c)) (high (look t b c)) []
    pairs-of b c = trans (cong (λ row → at row c) (at-each (each (λ c → cell (low c) (high c) [])) t b)) (at-each (λ c → cell (low c) (high c) []) (at t b) c)
    cell-is : (b c : Var _) → look (expanded ps (all-six es)) b c ≡ cell (low (look t b c)) (high (look t b c)) (got b c (all-six es))
    cell-is b c = trans (look-seen ps (all-six es) b c) (cong (λ k → cell (low k) (high k) (got b c (all-six es))) (pairs-of b c))
    there : (o : Order _) (v : Nat) → Known-as t o v → Stored (expanded ps (all-six es)) o v
    there o@(a , b , c) v (p , m , k) = subst ((a , v) ∈_) (sym (thirds-seen ps es b c))
      (entry-seen a b c v es (subst (λ q → (q , v) ∈ es) (snd (same-name p o) k) (none-lost h p v (in-the-list t p v m))))
    no-more : (o : Order _) (v : Nat) → Stored (expanded ps (all-six es)) o v → Known-as t o v
    no-more o@(a , b , c) v m =
      let p , n , k = seen-entry o v es (got-out a b c v (all-six es) (subst ((a , v) ∈_) (thirds-seen ps es b c) m))
          q , l , e = given p v (none-added h p v n)
      in q , l , trans e (sym k)

-- One count for each triple
Consistent : Ledger n → Set
Consistent {n} t = (o p : Order n) (v w : Nat) → Stored t o v → Stored t p w → key-of o ≡ key-of p → v ≡ w

never-refused : (t : Ledger n) (r i : Nat) → Consistent t → Σ (Slim n) λ s → (import-ledger t r i ≡ imported s) × Same-answers t s
never-refused t r i h = by (import-ledger t r i) (import-right t r i)
  where
  by : (x : Imported _) → Right-import t x → Σ (Slim _) λ s → (x ≡ imported s) × Same-answers t s
  by (imported s)    a                                = s , refl , a
  by (refused o v w) (n , (p , m , k) , (q , l , j)) = ⊥-elim (n (h p q v w m l (trans k (sym j))))

------------------------------------------------------------------------
-- 6. One answer more

-- What isn't answered yet, as the readers see it, has no entry.
not-found : (s : Slim n) (a b c : Var n) → answered (ledger (seen s)) (triple a b c) ≡ false → found (in-order (a , b , c)) (entries s) ≡ nothing
not-found s a b c h = by (found (in-order (a , b , c)) (entries s)) refl
  where
  third-there : (a : Var _) (v : Nat) (ts : List (Var _ × Nat)) → (a , v) ∈ ts → is-third a ts ≡ true
  third-there a v ((d , w) ∷ ts) (inl e) = cong (λ b → choose b true (is-third a ts)) (trans (cong (λ x → same a (fst x)) e) (same-self a))
  third-there a v ((d , w) ∷ ts) (inr m) = by (same a d)
    where
    by : (b : Bool) → choose b true (is-third a ts) ≡ true
    by true  = refl
    by false = third-there a v ts m
  by : (f : Maybe Nat) → found (in-order (a , b , c)) (entries s) ≡ f → f ≡ nothing
  by nothing  _ = refl
  by (just v) e = differ (trans (sym (first-says _ _ it-is)) h)
    where
    first-says : (p q : Bool) → p ≡ true → choose p true q ≡ true
    first-says true  q _ = refl
    first-says false q ()
    it-is : is-third a (thirds (look (ledger (seen s)) b c)) ≡ true
    it-is = third-there a v _ (subst (λ l → (a , v) ∈ thirds (look l b c)) (sym (seen-is s)) (subst ((a , v) ∈_) (sym (thirds-seen (pairs s) (entries s) b c)) (entry-seen a b c v (entries s) (found-there (in-order (a , b , c)) (entries s) v e))))

-- So a new answer is accepted, and the readers see CA35K's rule.
write-new : (s : Slim n) (a b c : Var n) (v : Nat) → answered (ledger (seen s)) (triple a b c) ≡ false →
            Σ (Slim n) λ s′ → (write s (a , b , c) v ≡ written s′) × (ledger (seen s′) ≡ store (ledger (seen s)) v ((a , b , c) ∷ other-orders a b c))
write-new s a b c v h = answer-triple s (a , b , c) v (rest s) (since s)
                      , trans (cong (λ f → from-entered-with s (enter-with (in-order (a , b , c)) v (entries s) f)) (not-found s a b c h))
                              (cong (λ es → written (slim (pairs s) (file (in-order (a , b , c) , v) ∷ es) (rest s) (since s))) (filed-told (stored s)))
                      , triple-seen s a b c v (rest s) (since s)

new-once : (o : Order n) (v : Nat) (es : List (Told n)) → found o es ≡ nothing → Different (λ e f → fst e ≡ fst f) es → Different (λ e f → fst e ≡ fst f) ((o , v) ∷ es)
new-once o v es f h = not-there o es f , h
