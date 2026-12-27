{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30K, the bounds. After each command of any history, under any policy, the entries
-- that some session refers to have together at most `budget` places, each entry counted once,
-- and there are at most `slots` sessions (`within`). Sessions that refer to one entry have the
-- same places of the same request (`Kept.alike`), so it doesn't matter which one is asked for
-- the charge, nor in which order they come (`taken-splits`).
module CA30K.Charge where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_ ; _==_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl ; ≤-suc)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (_≤ᵇ_ ; Means ; tested ; test-true ; +-assoc ; +-comm ; +-zero ; +-mono ; more ; never ; restores)
open import CA14C.Program using (map)
open import CA14C.Project using () renaming (size to length)
open import CA27G.Index using (session)
open import CA28Q.Bounded using (Bounded ; bounded ; bounded-by ; places ; request ; evict)
open import CA28Q.Bound using (request-within ; seat-empty)
open import CA29I.Fresh using (All ; All-found ; taken-all)
open import CA29I.Within using (dropped-all)
import CA29I.Pool as Each
open import CA30K.Pool

private variable
  A : Set

------------------------------------------------------------------------
-- 1. Identities

==-self : (n : Nat) → (n == n) ≡ true
==-self zero    = refl
==-self (suc n) = ==-self n

==-reads : (m n : Nat) → (m == n) ≡ true → m ≡ n
==-reads zero    zero    h = refl
==-reads zero    (suc n) ()
==-reads (suc m) zero    ()
==-reads (suc m) (suc n) h = cong suc (==-reads m n h)

==-flip : (m n : Nat) → (m == n) ≡ (n == m)
==-flip zero    zero    = refl
==-flip zero    (suc n) = refl
==-flip (suc m) zero    = refl
==-flip (suc m) (suc n) = ==-flip m n

just-reads : {i j : Nat} → just i ≡ just j → i ≡ j
just-reads {i} h = cong inside h
  where
  inside : Maybe Nat → Nat
  inside nothing  = i
  inside (just n) = n

-- What an entry is: places of one request
Content : Set → Set
Content A = Σ (Question A) λ q → Bounded A (Question.width q)

content : Tagged A → Content A
content (tagged (live _ q S) _) = q , S

-- Two sessions with the same identity have the same content.
Alike : Tagged A → Tagged A → Set
Alike T U = (i : Nat) → Tagged.entry T ≡ just i → Tagged.entry U ≡ just i → content T ≡ content U

Coherent : List (Tagged A) → Set
Coherent []       = ⊤
Coherent (T ∷ Ts) = All (Alike T) Ts × Coherent Ts

Under : Nat → Tagged A → Set
Under i T = (j : Nat) → Tagged.entry T ≡ just j → suc j ≤ i

private
  same-charge : (T U : Tagged A) → content T ≡ content U → charge-of T ≡ charge-of U
  same-charge (tagged (live _ _ _) _) (tagged (live _ _ _) _) h = cong (λ c → Bounded.used (snd c)) h

  all-map : {E : Set} {P Q : E → Set} → ({x : E} → P x → Q x) → (xs : List E) → All P xs → All Q xs
  all-map f []       h        = tt
  all-map f (x ∷ xs) (h , hs) = f h , all-map f xs hs

  either-true : (b : Bool) {c : Bool} → c ≡ true → (b || c) ≡ true
  either-true true  h = refl
  either-true false h = h

unknown : (i : Nat) (Ts : List (Tagged A)) → All (Under i) Ts → referred i Ts ≡ false
unknown i []                        h        = refl
unknown i (tagged S nothing ∷ Ts)  (h , hs) = unknown i Ts hs
unknown i (tagged S (just j) ∷ Ts) (h , hs) = by (i == j) refl
  where
  by : (b : Bool) → (i == j) ≡ b → (b || referred i Ts) ≡ false
  by true  e with ==-reads i j e
  ... | refl with never i (h i refl)
  ...   | ()
  by false e = unknown i Ts hs

------------------------------------------------------------------------
-- 2. The order doesn't matter, and `taken` only changes the order

private
  if-same : (b : Bool) {c d : Nat} → c ≡ d → if-first b c ≡ if-first b d
  if-same b h = cong (if-first b) h

swap-two : (S T : Tagged A) (Ts : List (Tagged A)) → Alike S T
         → adds-to (Tagged.entry S) (charge-of S) (T ∷ Ts) + adds-to (Tagged.entry T) (charge-of T) Ts ≡ adds-to (Tagged.entry T) (charge-of T) (S ∷ Ts) + adds-to (Tagged.entry S) (charge-of S) Ts
swap-two S@(tagged _ nothing)  T@(tagged _ nothing)  Ts h = refl
swap-two S@(tagged _ nothing)  T@(tagged _ (just j)) Ts h = sym (+-zero (if-first (referred j Ts) (charge-of T)))
swap-two S@(tagged _ (just i)) T@(tagged _ nothing)  Ts h = +-zero (if-first (referred i Ts) (charge-of S))
swap-two S@(tagged _ (just i)) T@(tagged _ (just j)) Ts h = trans (by (i == j) refl) (cong (λ b → if-first (b || referred j Ts) (charge-of T) + if-first (referred i Ts) (charge-of S)) (==-flip i j))
  where
  by : (b : Bool) → (i == j) ≡ b → if-first (b || referred i Ts) (charge-of S) + if-first (referred j Ts) (charge-of T) ≡ if-first (b || referred j Ts) (charge-of T) + if-first (referred i Ts) (charge-of S)
  by true  e with ==-reads i j e
  ... | refl = if-same (referred i Ts) (sym (same-charge S T (h i refl refl)))
  by false e = +-comm (if-first (referred i Ts) (charge-of S)) (if-first (referred j Ts) (charge-of T))

record Reordered (all : List (Tagged A)) (T : Tagged A) (Ts : List (Tagged A)) : Set where
  constructor reordered
  field
    charged  : charge all ≡ charge (T ∷ Ts)
    as-many  : length all ≡ suc (length Ts)
    coherent : Coherent (T ∷ Ts)
    refers   : (i : Nat) → referred i all ≡ referred i (T ∷ Ts)

Splits : List (Tagged A) → Maybe (Tagged A × List (Tagged A)) → Set
Splits all nothing         = ⊤
Splits all (just (T , Ts)) = Reordered all T Ts

private
  or-swap : (a b c : Bool) → (a || (b || c)) ≡ (b || (a || c))
  or-swap true  true  c = refl
  or-swap true  false c = refl
  or-swap false b     c = refl

taken-splits : (n : Nat) (all : List (Tagged A)) → Coherent all → Splits all (taken name-of n all)
taken-splits n []       h        = tt
taken-splits n (S ∷ Ss) (h , hs) = by (n == name-of S)
  where
  put : (r : Maybe (Tagged _ × List (Tagged _))) → All-found (Alike S) r → Splits Ss r → Splits (S ∷ Ss) (beside S r)
  put nothing         _        _ = tt
  put (just (T , Ts)) (g , gs) R = reordered
    (trans (cong₂ (now (Tagged.entry S)) charged)
      (trans (sym (+-assoc (adds-to (Tagged.entry S) (charge-of S) (T ∷ Ts)) (adds-to (Tagged.entry T) (charge-of T) Ts) (charge Ts)))
        (trans (cong (_+ charge Ts) (swap-two S T Ts g)) (+-assoc (adds-to (Tagged.entry T) (charge-of T) (S ∷ Ts)) (adds-to (Tagged.entry S) (charge-of S) Ts) (charge Ts)))))
    (cong suc as-many) (((λ i a b → sym (g i b a)) , fst coherent) , (gs , snd coherent))
    (λ i → trans (cong (is i (Tagged.entry S) ||_) (refers i)) (or-swap (is i (Tagged.entry S)) (is i (Tagged.entry T)) (referred i Ts)))
    where
    open Reordered R
    now : (e : Maybe Nat) → adds-to e (charge-of S) Ss ≡ adds-to e (charge-of S) (T ∷ Ts)
    now nothing  = refl
    now (just i) = cong (λ b → if-first b (charge-of S)) (refers i)
    cong₂ : {a a′ b b′ : Nat} → a ≡ a′ → b ≡ b′ → a + b ≡ a′ + b′
    cong₂ refl refl = refl
  by : (b : Bool) → Splits (S ∷ Ss) (Each.taken-if b name-of n S Ss)
  by true  = reordered refl refl (h , hs) (λ i → refl)
  by false = put (taken name-of n Ss) (taken-all (Alike S) name-of n Ss h) (taken-splits n Ss hs)

------------------------------------------------------------------------
-- 3. Entries that are given up

-- A session that still has an entry has the one it had.
was : (ns : List Nat) (T : Tagged A) (i : Nat) → Tagged.entry (emptied ns T) ≡ just i → (Tagged.entry T ≡ just i) × ((content (emptied ns T) ≡ content T) × (among i ns ≡ false))
was ns (tagged S nothing)                  i ()
was ns T@(tagged S@(live _ _ _) (just j)) i e = by (among j ns) refl e
  where
  by : (b : Bool) → among j ns ≡ b → Tagged.entry (emptied-if b T) ≡ just i → (just j ≡ just i) × ((content (emptied-if b T) ≡ content T) × (among i ns ≡ false))
  by true  a ()
  by false a h = h , refl , subst (λ k → among k ns ≡ false) (just-reads h) a

emptied-alike : (ns : List Nat) (T : Tagged A) (Ts : List (Tagged A)) → All (Alike T) Ts → All (Alike (emptied ns T)) (map (emptied ns) Ts)
emptied-alike ns T []       h        = tt
emptied-alike ns T (U ∷ Us) (h , hs) = (λ i a b → trans (fst (snd (was ns T i a))) (trans (h i (fst (was ns T i a)) (fst (was ns U i b))) (sym (fst (snd (was ns U i b)))))) , emptied-alike ns T Us hs

emptied-coherent : (ns : List Nat) (Ts : List (Tagged A)) → Coherent Ts → Coherent (map (emptied ns) Ts)
emptied-coherent ns []       h        = tt
emptied-coherent ns (T ∷ Ts) (h , hs) = emptied-alike ns T Ts h , emptied-coherent ns Ts hs

-- The others keep their references.
others-stay : (ns : List Nat) (i : Nat) (Ts : List (Tagged A)) → among i ns ≡ false → referred i (map (emptied ns) Ts) ≡ referred i Ts
others-stay ns i []                            a = refl
others-stay ns i (tagged S nothing ∷ Ts)      a = others-stay ns i Ts a
others-stay ns i (T@(tagged S (just j)) ∷ Ts) a = by (among j ns) refl
  where
  different : among j ns ≡ true → (b : Bool) → (i == j) ≡ b → referred i (map (emptied ns) Ts) ≡ (b || referred i Ts)
  different g true  e with ==-reads i j e
  ... | refl with trans (sym a) g
  ...   | ()
  different g false e = others-stay ns i Ts a
  by : (b : Bool) → among j ns ≡ b → (is i (Tagged.entry (emptied-if b T)) || referred i (map (emptied ns) Ts)) ≡ ((i == j) || referred i Ts)
  by true  g = different g (i == j) refl
  by false g = cong ((i == j) ||_) (others-stay ns i Ts a)

emptied-less : (ns : List Nat) (Ts : List (Tagged A)) → charge (map (emptied ns) Ts) ≤ charge Ts
emptied-less ns []       = tt
emptied-less ns (T ∷ Ts) = +-mono (adds-to (Tagged.entry (emptied ns T)) (charge-of (emptied ns T)) (map (emptied ns) Ts)) (adds-to (Tagged.entry T) (charge-of T) Ts) (charge (map (emptied ns) Ts)) (charge Ts) (one T) (emptied-less ns Ts)
  where
  one : (T : Tagged _) → adds-to (Tagged.entry (emptied ns T)) (charge-of (emptied ns T)) (map (emptied ns) Ts) ≤ adds-to (Tagged.entry T) (charge-of T) Ts
  one (tagged S nothing)      = tt
  one T@(tagged S (just j)) = by (among j ns) refl
    where
    by : (b : Bool) → among j ns ≡ b → adds-to (Tagged.entry (emptied-if b T)) (charge-of (emptied-if b T)) (map (emptied ns) Ts) ≤ adds-to (just j) (charge-of T) Ts
    by true  g = tt
    by false g = subst (λ r → if-first r (charge-of T) ≤ if-first (referred j Ts) (charge-of T)) (sym (others-stay ns j Ts g)) (≤-refl (if-first (referred j Ts) (charge-of T)))

------------------------------------------------------------------------
-- 4. What stays true of a pool

-- The charge is the number of places, and a session without an entry has none.
None : Maybe Nat → Nat → Set
None nothing  u = u ≡ 0
None (just _) u = ⊤

Honest : Tagged A → Set
Honest (tagged (live _ _ S) e) = (Bounded.used S ≡ places (Bounded.index S)) × None e (Bounded.used S)

Older : Nat → Tagged A → Set
Older x T = suc (name-of T) ≤ x

-- All that a session is asked for by itself
Fine : (next fresh : Nat) → Tagged A → Set
Fine x i T = Honest T × (Under i T × Older x T)

record Kept (s b : Nat) (P : Pool A) : Set where
  constructor kept
  open Pool P
  field
    limits : (slots ≡ s) × (budget ≡ b)
    fine   : All (Fine next fresh-id) sessions
    alike  : Coherent sessions
    enough : charge sessions ≤ b
    few    : length sessions ≤ s

empty-kept : (s b : Nat) → Kept {A} s b (empty s b)
empty-kept s b = kept (refl , refl) tt tt tt tt

emptied-fine : (ns : List Nat) (x i : Nat) (T : Tagged A) → Fine x i T → Fine x i (emptied ns T)
emptied-fine ns x i (tagged S nothing)                h = h
emptied-fine ns x i T@(tagged (live n q S) (just j)) h@(_ , _ , o) = by (among j ns)
  where
  by : (b : Bool) → Fine x i (emptied-if b T)
  by true  = (empty-honest S , dropped-all S) , (λ _ ()) , o
    where
    empty-honest : {m : Nat} (S : Bounded _ m) → Bounded.used (evict [] S) ≡ places (Bounded.index (evict [] S))
    empty-honest (bounded _ _ _ _ (session _ _ _ _)) = refl
  by false = h

record Ready (s b x i : Nat) (r : Tagged A × List (Tagged A)) : Set where
  constructor ready
  field
    all-fine : Fine x i (fst r) × All (Fine x i) (snd r)
    coherent : Coherent (fst r ∷ snd r)
    enough   : charge (fst r ∷ snd r) ≤ b
    few      : suc (length (snd r)) ≤ s

private
  map-length : {E F : Set} (f : E → F) (xs : List E) → length (map f xs) ≡ length xs
  map-length f []       = refl
  map-length f (_ ∷ xs) = cong suc (map-length f xs)

  all-emptied : (ns : List Nat) (x i : Nat) (Ts : List (Tagged A)) → All (Fine x i) Ts → All (Fine x i) (map (emptied ns) Ts)
  all-emptied ns x i []       h        = tt
  all-emptied ns x i (T ∷ Ts) (h , hs) = emptied-fine ns x i T h , all-emptied ns x i Ts hs

roomy-ready : (p : Policy) (s b x i n : Nat) (T : Tagged A) (Ts : List (Tagged A)) → Ready s b x i (T , Ts) → Ready s b x i (roomy p b i n T Ts)
roomy-ready p s b x i n T Ts R@(ready (f , fs) c e l) = by ((n + charge (T ∷ Ts)) ≤ᵇ b)
  where
  ns = p b n (told-to i T Ts)
  by : (d : Bool) → Ready s b x i (roomy-if d p b i n T Ts)
  by true  = R
  by false = ready (emptied-fine ns x i T f , all-emptied ns x i Ts fs) (emptied-coherent ns (T ∷ Ts) c) (≤-trans (charge (map (emptied ns) (T ∷ Ts))) (charge (T ∷ Ts)) b (emptied-less ns (T ∷ Ts)) e)
    (subst (λ k → suc k ≤ s) (sym (map-length (emptied ns) Ts)) l)

------------------------------------------------------------------------
-- 5. One command

private
  up : (x i : Nat) {T : Tagged A} → Fine x i T → Fine x (suc i) T
  up x i (h , u , o) = h , (λ j e → ≤-suc (suc j) i (u j e)) , o

  up-name : (x i : Nat) {T : Tagged A} → Fine x i T → Fine (suc x) i T
  up-name x i {T} (h , u , o) = h , u , ≤-suc (suc (name-of T)) x o

  keeps-fit : (w u l : Nat) → keeping w u l ≡ grows → (u + w) ≤ l
  keeps-fit zero    u l ()
  keeps-fit (suc w) u l e = by ((u + suc w) ≤ᵇ l) refl (tested (u + suc w) l)
    where
    by : (c : Bool) → ((u + suc w) ≤ᵇ l) ≡ c → Means (u + suc w) l c → (u + suc w) ≤ l
    by true  _ h = h
    by false q h with trans (sym e) (cong keeping-if q)
    ... | ()

-- With a new identity, an entry is charged in full, and what is behind it as before.
new-entry : (i : Nat) (S : Live A) (Ts : List (Tagged A)) → All (Under i) Ts → charge (tagged S (just i) ∷ Ts) ≡ Each.charge-of S + charge Ts
new-entry i S Ts h = cong (λ r → if-first r (Each.charge-of S) + charge Ts) (unknown i Ts h)

new-alike : (i : Nat) (S : Live A) (Ts : List (Tagged A)) → All (Under i) Ts → All (Alike (tagged S (just i))) Ts
new-alike i S Ts h = all-map (λ {U} u j a b → no-one U u j a b) Ts h
  where
  no-one : (U : Tagged _) → Under i U → (j : Nat) → just i ≡ just j → Tagged.entry U ≡ just j → content (tagged S (just i)) ≡ content U
  no-one U u j a b with never i (u i (trans b (cong just (sym (just-reads a)))))
  ... | ()

nothing-alike : (S : Live A) (Ts : List (Tagged A)) → All (Alike (tagged S nothing)) Ts
nothing-alike S []       = tt
nothing-alike S (T ∷ Ts) = (λ _ ()) , nothing-alike S Ts

module _ {A : Set} (p : Policy) where

  looked-up-kept : (s b x i k : Nat) (r : Tagged A × List (Tagged A)) → Ready s b x i r → Kept s b (snd (looked-up p s b x i k r))
  looked-up-kept s b x i k (T@(tagged (live n q S@(bounded _ _ _ u _)) e) , Ts) (ready (f@((h , _) , _ , o) , fs) c g l) = by (keeping w u (b - D)) refl
    where
    w = wants S k
    D = charge Ts
    under = all-map (λ h → fst (snd h)) Ts fs
    by : (d : Keeping) → keeping w u (b - D) ≡ d → Kept s b (snd (looked-up-as p s b x i k d (T , Ts)))
    by stays _ = kept (refl , refl) (f , fs) c g l
    by grows j = kept (refl , refl) (((fst (snd now) , tt) , (λ j e → subst (λ k → suc k ≤ suc i) (just-reads e) (≤-refl (suc i))) , o) , all-map (λ {U} → up x i {U}) Ts fs) (new-alike i S′ Ts under , snd c)
      (subst (_≤ b) (sym (new-entry i S′ Ts under)) (subst (Bounded.used (Live.held S′) + D ≤_) whole (+-mono (Bounded.used (Live.held S′)) (b - D) D D (≤-trans (Bounded.used (Live.held S′)) (u + w) (b - D) (snd (snd now)) (keeps-fit w u (b - D) j)) (≤-refl D)))) l
      where
      now = request-within (u + w) (limited (u + w) S) (refl , h , subst (u ≤_) (+-comm w u) (more w u)) k
      S′  = live n q (snd (request (limited (u + w) S) k))
      whole : (b - D) + D ≡ b
      whole = trans (+-comm (b - D) D) (restores b D (≤-trans D (charge (T ∷ Ts)) b (more (adds-to e u Ts) D) g))

  forked-kept : (s b x i : Nat) (T : Tagged A) (Ts : List (Tagged A)) → Ready s b x i (T , Ts) → suc (suc (length Ts)) ≤ s → Kept s b (snd (on-fork p s b x i true (T ∷ Ts) (just (T , Ts))))
  forked-kept s b x i T@(tagged (live n q S) e) Ts (ready (f@(h , u , _) , fs) c g l) free =
    kept (refl , refl) ((h , u , ≤-refl (suc x)) , up-name x i {T} f , all-map (λ {U} → up-name x i {U}) Ts fs) (((λ i a b → refl) , fst c) , c) (subst (_≤ b) (sym (nothing-more e)) g) free
    where
    nothing-more : (e : Maybe Nat) → adds-to e (Bounded.used S) (tagged (live n q S) e ∷ Ts) + charge (tagged (live n q S) e ∷ Ts) ≡ charge (tagged (live n q S) e ∷ Ts)
    nothing-more nothing  = refl
    nothing-more (just j) = cong (λ d → if-first (d || referred j Ts) (Bounded.used S) + charge (tagged (live n q S) (just j) ∷ Ts)) (==-self j)

  cleared-kept : (s b x i : Nat) (bs : List Bool) (r : Tagged A × List (Tagged A)) → Ready s b x i r → Kept s b (snd (cleared-in p s b x i bs r))
  cleared-kept s b x i bs (tagged (live n q S) nothing , Ts)      (ready fs c g l) = kept (refl , refl) fs c g l
  cleared-kept s b x i bs (T@(tagged (live n q S) (just j)) , Ts) (ready ((_ , _ , o) , fs) c g l) = by ((Bounded.used (evict bs S) + charge Ts) ≤ᵇ b) (tested (Bounded.used (evict bs S) + charge Ts) b)
    where
    S′ = live n q (evict bs S)
    under = all-map (λ h → fst (snd h)) Ts fs
    honest : {m : Nat} (bs : List Bool) (S : Bounded A m) → Bounded.used (evict bs S) ≡ places (Bounded.index (evict bs S))
    honest bs (bounded _ _ _ _ (session _ _ _ _)) = refl
    by : (d : Bool) → Means (Bounded.used (evict bs S) + charge Ts) b d → Kept s b (snd (smaller p s b x i d n q (evict bs S) Ts))
    by true  h = kept (refl , refl) (((honest bs S , tt) , (λ j e → subst (λ k → suc k ≤ suc i) (just-reads e) (≤-refl (suc i))) , o) , all-map (λ {U} → up x i {U}) Ts fs) (new-alike i S′ Ts under , snd c) (subst (_≤ b) (sym (new-entry i S′ Ts under)) h) l
    by false _ = kept (refl , refl) (((honest [] (evict bs S) , dropped-all (evict bs S)) , (λ _ ()) , o) , fs) (nothing-alike (live n q (evict [] (evict bs S))) Ts , snd c)
      (≤-trans (charge Ts) (charge (T ∷ Ts)) b (more (adds-to (just j) (charge-of T) Ts) (charge Ts)) g) l

  private
    found-ready : (s b x i : Nat) (all : List (Tagged A)) (T : Tagged A) (Ts : List (Tagged A)) → Kept s b (pool s b x i all) → Reordered all T Ts → Fine x i T × All (Fine x i) Ts → Ready s b x i (T , Ts)
    found-ready s b x i all T Ts K R f = ready f (Reordered.coherent R) (subst (_≤ b) (Reordered.charged R) (Kept.enough K)) (subst (_≤ s) (Reordered.as-many R) (Kept.few K))

  told-kept : (s b : Nat) (c : Command A) (P : Pool A) → Kept s b P → Kept s b (snd (told p c P))
  told-kept s b (open-new q@(question m ws f δ t)) (pool .s .b x i all) K@(kept (refl , refl) h c e l) = by (length all < s) (tested (suc (length all)) s)
    where
    by : (d : Bool) → Means (suc (length all)) s d → Kept s b (snd (on-open p s b x i d all q))
    by true  free = kept (refl , refl) (((sym (seat-empty m _ _) , refl) , (λ _ ()) , ≤-refl (suc x)) , all-map (λ {U} → up-name x i {U}) all h) (nothing-alike (live x q (bounded-by 0 m ws f δ t)) all , c) e free
    by false _    = K
  told-kept s b (fork n) (pool .s .b x i all) K@(kept (refl , refl) h c e l) = by (length all < s) (tested (suc (length all)) s) (taken name-of n all) (taken-splits n all c) (taken-all (Fine x i) name-of n all h)
    where
    by : (d : Bool) → Means (suc (length all)) s d → (r : Maybe (Tagged A × List (Tagged A))) → Splits all r → All-found (Fine x i) r → Kept s b (snd (on-fork p s b x i d all r))
    by true  _    nothing                                  _ _ = K
    by false _    nothing                                  _ _ = K
    by false _    (just _)                                 _ _ = K
    by true  free (just (T@(tagged (live _ _ _) _) , Ts)) R f = forked-kept s b x i T Ts (found-ready s b x i all T Ts K R f) (subst (λ k → suc k ≤ s) (Reordered.as-many R) free)
  told-kept s b (lookup n k) (pool .s .b x i all) K@(kept (refl , refl) h c e l) = by (taken name-of n all) (taken-splits n all c) (taken-all (Fine x i) name-of n all h)
    where
    by : (r : Maybe (Tagged A × List (Tagged A))) → Splits all r → All-found (Fine x i) r → Kept s b (snd (on-lookup p s b x i k all r))
    by nothing         _ _ = K
    by (just (T , Ts)) R f = looked-up-kept s b x i k (roomy p b i (needs T Ts k) T Ts) (roomy-ready p s b x i (needs T Ts k) T Ts (found-ready s b x i all T Ts K R f))
  told-kept s b (release n) (pool .s .b x i all) K@(kept (refl , refl) h c e l) = by (taken name-of n all) (taken-splits n all c) (taken-all (Fine x i) name-of n all h)
    where
    by : (r : Maybe (Tagged A × List (Tagged A))) → Splits all r → All-found (Fine x i) r → Kept s b (snd (on-release p s b x i all r))
    by nothing         _ _        = K
    by (just (T , Ts)) R (_ , fs) = kept (refl , refl) fs (snd (Reordered.coherent R))
      (≤-trans (charge Ts) (charge (T ∷ Ts)) b (more (adds-to (Tagged.entry T) (charge-of T) Ts) (charge Ts)) (subst (_≤ b) (Reordered.charged R) e))
      (≤-trans (length Ts) (suc (length Ts)) s (more 1 (length Ts)) (subst (_≤ s) (Reordered.as-many R) l))
  told-kept s b (clear n bs) (pool .s .b x i all) K@(kept (refl , refl) h c e l) = by (taken name-of n all) (taken-splits n all c) (taken-all (Fine x i) name-of n all h)
    where
    by : (r : Maybe (Tagged A × List (Tagged A))) → Splits all r → All-found (Fine x i) r → Kept s b (snd (on-clear p s b x i bs all r))
    by nothing         _ _ = K
    by (just (T , Ts)) R f = cleared-kept s b x i bs (T , Ts) (found-ready s b x i all T Ts K R f)

  ----------------------------------------------------------------------
  -- 6. Any history

  history-kept : (s b : Nat) (cs : List (Command A)) (P : Pool A) → Kept s b P → All (λ r → Kept s b (snd r)) (history p cs P)
  history-kept s b []       P K = tt
  history-kept s b (c ∷ cs) P K = now , history-kept s b cs (snd (told p c P)) now
    where now = told-kept s b c P K

  within : (s b : Nat) (cs : List (Command A)) → All (λ r → (charge (Pool.sessions (snd r)) ≤ b) × (length (Pool.sessions (snd r)) ≤ s)) (history p cs (empty s b))
  within s b cs = all-map (λ K → Kept.enough K , Kept.few K) (history p cs (empty s b)) (history-kept s b cs (empty s b) (empty-kept s b))

------------------------------------------------------------------------
-- 7. What a fork and a release change, and CA29I's charge

-- A fork adds nothing to the charge, whatever the budget is.
fork-free : (n x : Nat) (q : Question A) (S : Bounded A (Question.width q)) (e : Maybe Nat) (Ts : List (Tagged A))
          → charge (tagged (live x q S) e ∷ tagged (live n q S) e ∷ Ts) ≡ charge (tagged (live n q S) e ∷ Ts)
fork-free n x q S nothing  Ts = refl
fork-free n x q S (just j) Ts = cong (λ d → if-first (d || referred j Ts) (Bounded.used S) + charge (tagged (live n q S) (just j) ∷ Ts)) (==-self j)

-- An entry is given back with its last reference, and not before. `all` is what `T` was taken from.
release-returns : (all : List (Tagged A)) (T : Tagged A) (Ts : List (Tagged A)) → Reordered all T Ts → (i : Nat) → Tagged.entry T ≡ just i
                → charge all ≡ if-first (referred i Ts) (charge-of T) + charge Ts
release-returns all T Ts R i h = trans (Reordered.charged R) (cong (λ e → adds-to e (charge-of T) Ts + charge Ts) h)

-- CA29I charges each session for all its places. That is never less.
never-more : (Ts : List (Tagged A)) → charge Ts ≤ Each.charge (map Tagged.on Ts)
never-more []       = tt
never-more (T ∷ Ts) = +-mono (adds-to (Tagged.entry T) (charge-of T) Ts) (charge-of T) (charge Ts) (Each.charge (map Tagged.on Ts)) (one (Tagged.entry T)) (never-more Ts)
  where
  if : (b : Bool) → if-first b (charge-of T) ≤ charge-of T
  if true  = tt
  if false = ≤-refl (charge-of T)
  one : (e : Maybe Nat) → adds-to e (charge-of T) Ts ≤ charge-of T
  one nothing  = tt
  one (just i) = if (referred i Ts)

-- There is one reference for a session at most.
references-few : (Ts : List (Tagged A)) → references Ts ≤ length Ts
references-few []                        = tt
references-few (tagged _ nothing ∷ Ts)  = ≤-suc (references Ts) (length Ts) (references-few Ts)
references-few (tagged _ (just _) ∷ Ts) = references-few Ts
