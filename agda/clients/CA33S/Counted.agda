{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33S, what the map of wishes means. For each version and each path, the map has the
-- part that the scan's list has for that session, and the number beside it is how many there
-- are (`Shows`). Each change of the list has its counterpart. The part that all give up is
-- the same, though the map goes through the wishes in another order: it lies in each part, it
-- is one of them, and there is only one such part (`same-agreed`).
module CA33S.Counted where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _==_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import CA13D.Arithmetic using (+-cancel)
open import CA14C.Project using () renaming (size to length)
open import CA29I.Fresh using (All)
open import CA30K.Charge using (==-self ; ==-reads)
open import CA31L.Kept using (Pairs)
open import CA32K.Laws using (find-put ; find-put-other ; find-drop ; find-drop-other ; total-put ; total-drop)
open import CA33K.Groups using (two ; same-path? ; same-name?)
open import CA33L.Bound using (Apart ; all-map ; _inside_ ; common-inside)
open import CA33L.Wishes using (Wish ; wish ; without ; beyond ; kept-unless ; askers ; askers-if ; agreed ; agreed-if ; with-part)
open import CA32K.Named using (total ; of-maybe)
open import CA33S.Wished

------------------------------------------------------------------------
-- 1. The list, read by versions and paths

-- The same path, for a version that is the same or isn't
the-part : {p q : Path} → Bool → (p ≡ q) ⊎ (p ≡ q → ⊥) → List Bool → Maybe (List Bool) → Maybe (List Bool)
the-part true  (inl _) bs r = just bs
the-part true  (inr _) bs r = r
the-part false _       bs r = r

part-at : Nat → Path → List Wish → Maybe (List Bool)
part-at j p []                 = nothing
part-at j p (wish n i bs ∷ ws) = the-part (j == i) (same-path? (path n) p) bs (part-at j p ws)

number : Nat → List Wish → Nat
number j ws = length (askers j ws)

private
  clash : {X : Set} → false ≡ true → X
  clash ()

  yes : (p : Path) (b : Bool) (bs : List Bool) (r : Maybe (List Bool)) → the-part b (same-path? p p) bs r ≡ the-part b (inl {A = p ≡ p} {B = p ≡ p → ⊥} refl) bs r
  yes p b bs r = by (same-path? p p)
    where
    by : (d : (p ≡ p) ⊎ (p ≡ p → ⊥)) → the-part b d bs r ≡ the-part b (inl {A = p ≡ p} {B = p ≡ p → ⊥} refl) bs r
    by (inr d) = ⊥-elim (d refl)
    by (inl e) = same b
      where
      same : (b : Bool) → the-part b (inl {B = p ≡ p → ⊥} e) bs r ≡ the-part b (inl {A = p ≡ p} {B = p ≡ p → ⊥} refl) bs r
      same true  = refl
      same false = refl

  no : (p q : Path) (b : Bool) (bs : List Bool) (r : Maybe (List Bool)) → (p ≡ q → ⊥) → the-part b (same-path? p q) bs r ≡ r
  no p q b bs r d = by b (same-path? p q)
    where
    by : (b : Bool) (c : (p ≡ q) ⊎ (p ≡ q → ⊥)) → the-part b c bs r ≡ r
    by true  (inl e) = ⊥-elim (d e)
    by true  (inr _) = refl
    by false _       = refl

  other-version : (p q : Path) (bs : List Bool) (r : Maybe (List Bool)) → the-part false (same-path? p q) bs r ≡ r
  other-version p q bs r = refl

  differ : (m n : Nat) → (m == n) ≡ false → path m ≡ path n → ⊥
  differ m n d e = clash (trans (sym d) (trans (cong (m ==_) (sym (CA32K.Laws.same-name m n e))) (==-self m)))

  not-same : (m n : Nat) → (m ≡ n → ⊥) → (m == n) ≡ false
  not-same m n d = by (m == n) refl
    where
    by : (b : Bool) → (m == n) ≡ b → b ≡ false
    by true  e = ⊥-elim (d (==-reads m n e))
    by false _ = refl

-- Each wish by n is about version j.
Only-about : (name version : Nat) → List Wish → Set
Only-about n j ws = All (λ w → (n == Wish.who w) ≡ true → Wish.version w ≡ j) ws

------------------------------------------------------------------------
-- 2. Without the wish of one session

-- Another session, or another version
without-other : (n j k : Nat) (p : Path) (ws : List Wish) → Only-about n j ws → (path n ≡ p → k ≡ j → ⊥) → part-at k p (without n ws) ≡ part-at k p ws
without-other n j k p []                 h        d = refl
without-other n j k p (wish m i bs ∷ ws) (h , hs) d = by (n == m) refl
  where
  rest = without-other n j k p ws hs d
  by : (b : Bool) → (n == m) ≡ b → part-at k p (kept-unless b (wish m i bs) (without n ws)) ≡ part-at k p (wish m i bs ∷ ws)
  by false _ = cong (the-part (k == i) (same-path? (path m) p) bs) rest
  by true  e with ==-reads n m e
  ... | refl = trans rest (sym (gone (k == i) refl (same-path? (path n) p)))
    where
    gone : (b : Bool) → (k == i) ≡ b → (c : (path n ≡ p) ⊎ (path n ≡ p → ⊥)) → the-part b c bs (part-at k p ws) ≡ part-at k p ws
    gone false _ _       = refl
    gone true  f (inr _) = refl
    gone true  f (inl q) = ⊥-elim (d q (trans (==-reads k i f) (h e)))

without-own : (n k : Nat) (ws : List Wish) → part-at k (path n) (without n ws) ≡ nothing
without-own n k []                 = refl
without-own n k (wish m i bs ∷ ws) = by (n == m) refl
  where
  by : (b : Bool) → (n == m) ≡ b → part-at k (path n) (kept-unless b (wish m i bs) (without n ws)) ≡ nothing
  by true  _ = without-own n k ws
  by false e = trans (no (path m) (path n) (k == i) bs _ (λ q → differ n m e (sym q))) (without-own n k ws)

-- A session that has no wish loses none.
none-lost : (n : Nat) (ws : List Wish) → All (λ w → (n == Wish.who w) ≡ false) ws → without n ws ≡ ws
none-lost n []       h        = refl
none-lost n (w ∷ ws) (h , hs) = trans (cong (λ b → kept-unless b w (without n ws)) h) (cong (w ∷_) (none-lost n ws hs))

-- What a session's wish counts for
counts : Maybe (List Bool) → Nat
counts nothing  = 0
counts (just _) = 1

part-none : (n k : Nat) (ws : List Wish) → All (λ w → (n == Wish.who w) ≡ false) ws → part-at k (path n) ws ≡ nothing
part-none n k ws h = trans (cong (part-at k (path n)) (sym (none-lost n ws h))) (without-own n k ws)

private
  plus-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
  plus-suc zero    b = refl
  plus-suc (suc a) b = cong suc (plus-suc a b)

without-number : (n k : Nat) (ws : List Wish) → Pairs Apart ws → number k ws ≡ counts (part-at k (path n) ws) + number k (without n ws)
without-number n k []                 _        = refl
without-number n k (wish m i bs ∷ ws) (a , as) = by (n == m) refl
  where
  by : (b : Bool) → (n == m) ≡ b → number k (wish m i bs ∷ ws) ≡ counts (part-at k (path n) (wish m i bs ∷ ws)) + number k (kept-unless b (wish m i bs) (without n ws))
  by true  e with ==-reads n m e
  ... | refl = trans (cong (λ vs → length (askers-if (k == i) n (askers k vs))) (sym (none-lost n ws a)))
      (trans (here (k == i)) (cong (λ r → counts r + number k (without n ws)) (sym (yes (path n) (k == i) bs (part-at k (path n) ws)))))
    where
    here : (b : Bool) → length (askers-if b n (askers k (without n ws))) ≡ counts (the-part b (inl {A = path n ≡ path n} {B = path n ≡ path n → ⊥} refl) bs (part-at k (path n) ws)) + number k (without n ws)
    here true  = refl
    here false = cong (λ r → counts r + number k (without n ws)) (sym (part-none n k ws a))
  by false e = trans (there (k == i) (without-number n k ws as)) (cong (λ r → counts r + length (askers-if (k == i) m (askers k (without n ws)))) (sym (no (path m) (path n) (k == i) bs _ (λ q → differ n m e (sym q)))))
    where
    there : (b : Bool) → number k ws ≡ counts (part-at k (path n) ws) + number k (without n ws) → length (askers-if b m (askers k ws)) ≡ counts (part-at k (path n) ws) + length (askers-if b m (askers k (without n ws)))
    there true  h = trans (cong suc h) (sym (plus-suc (counts (part-at k (path n) ws)) (number k (without n ws))))
    there false h = h

------------------------------------------------------------------------
-- 3. Without the wishes about one version

beyond-own : (j : Nat) (ws : List Wish) → ((p : Path) → part-at j p (beyond j ws) ≡ nothing) × (number j (beyond j ws) ≡ 0)
beyond-own j []                 = (λ p → refl) , refl
beyond-own j (wish m i bs ∷ ws) = by (j == i) refl
  where
  rest = beyond-own j ws
  by : (b : Bool) → (j == i) ≡ b → let vs = kept-unless b (wish m i bs) (beyond j ws) in ((p : Path) → part-at j p vs ≡ nothing) × (number j vs ≡ 0)
  by true  _ = rest
  by false e = (λ p → trans (cong (λ b → the-part b (same-path? (path m) p) bs (part-at j p (beyond j ws))) e) (fst rest p)) , trans (cong (λ b → length (askers-if b m (askers j (beyond j ws)))) e) (snd rest)

beyond-other : (j k : Nat) (ws : List Wish) → (k ≡ j → ⊥) → ((p : Path) → part-at k p (beyond j ws) ≡ part-at k p ws) × (number k (beyond j ws) ≡ number k ws)
beyond-other j k []                 d = (λ p → refl) , refl
beyond-other j k (wish m i bs ∷ ws) d = by (j == i) refl
  where
  rest = beyond-other j k ws d
  by : (b : Bool) → (j == i) ≡ b → let vs = kept-unless b (wish m i bs) (beyond j ws) in ((p : Path) → part-at k p vs ≡ part-at k p (wish m i bs ∷ ws)) × (number k vs ≡ number k (wish m i bs ∷ ws))
  by false _ = (λ p → cong (the-part (k == i) (same-path? (path m) p) bs) (fst rest p)) , same (k == i)
    where
    same : (c : Bool) → length (askers-if c m (askers k (beyond j ws))) ≡ length (askers-if c m (askers k ws))
    same true  = cong suc (snd rest)
    same false = snd rest
  by true  e = (λ p → trans (fst rest p) (sym (cong (λ b → the-part b (same-path? (path m) p) bs (part-at k p ws)) off))) , trans (snd rest) (sym (cong (λ b → length (askers-if b m (askers k ws))) off))
    where
    off : (k == i) ≡ false
    off = not-same k i (λ q → d (trans q (sym (==-reads j i e))))

------------------------------------------------------------------------
-- 4. The map shows the list, and keeps nothing more: each session's part once, and as many
-- wishes as the list.

-- So many parts stand in a map.
kept-parts : Index (List Bool) → Nat
kept-parts = total (λ _ → 1)

all-wishes : Wishes → Nat
all-wishes = total Asks.many

without-length : (n j : Nat) (ws : List Wish) → Only-about n j ws → Pairs Apart ws → length ws ≡ counts (part-at j (path n) ws) + length (without n ws)
without-length n j []                 _        _        = refl
without-length n j (wish m i bs ∷ ws) (h , hs) (a , as) = by (n == m) refl
  where
  by : (b : Bool) → (n == m) ≡ b → suc (length ws) ≡ counts (part-at j (path n) (wish m i bs ∷ ws)) + length (kept-unless b (wish m i bs) (without n ws))
  by true  e with ==-reads n m e
  ... | refl = trans (cong (λ vs → suc (length vs)) (sym (none-lost n ws a))) (cong (λ r → counts r + length (without n ws)) (sym (trans (yes (path n) (j == i) bs (part-at j (path n) ws)) (there (j == i) (trans (cong (j ==_) (h e)) (==-self j))))))
    where
    there : (b : Bool) → b ≡ true → the-part b (inl {A = path n ≡ path n} {B = path n ≡ path n → ⊥} refl) bs (part-at j (path n) ws) ≡ just bs
    there true  _ = refl
    there false ()
  by false e = trans (cong suc (without-length n j ws hs as)) (trans (sym (plus-suc (counts (part-at j (path n) ws)) (length (without n ws))))
    (cong (λ r → counts r + suc (length (without n ws))) (sym (no (path m) (path n) (j == i) bs _ (λ q → differ n m e (sym q))))))

beyond-length : (j : Nat) (ws : List Wish) → length ws ≡ number j ws + length (beyond j ws)
beyond-length j []                 = refl
beyond-length j (wish m i bs ∷ ws) = by (j == i)
  where
  by : (b : Bool) → suc (length ws) ≡ length (askers-if b m (askers j ws)) + length (kept-unless b (wish m i bs) (beyond j ws))
  by true  = cong suc (beyond-length j ws)
  by false = trans (cong suc (beyond-length j ws)) (sym (plus-suc (number j ws) (length (beyond j ws))))

record Shows (W : Wishes) (ws : List Wish) : Set where
  constructor shows
  field
    parts-same : (j : Nat) (p : Path) → find (Asks.parts (asks-of j W)) p ≡ part-at j p ws
    many-same  : (j : Nat) → Asks.many (asks-of j W) ≡ number j ws
    parts-once : (j : Nat) → kept-parts (Asks.parts (asks-of j W)) ≡ Asks.many (asks-of j W)
    all-same   : all-wishes W ≡ length ws

shows-none : Shows leaf []
shows-none = shows (λ j p → refl) (λ j → refl) (λ j → refl) refl

private
  -- For a version, what the map has after its wishes were replaced by K. If there is none, the
  -- parts must be gone too.
  kept-own : (j : Nat) (c : Nat) (P : Index (List Bool)) (W : Wishes) → (c ≡ 0 → (p : Path) → find P p ≡ nothing)
           → ((p : Path) → find (Asks.parts (asks-of j (keep-asks (path j) (asks c P) W))) p ≡ find P p) × (Asks.many (asks-of j (keep-asks (path j) (asks c P) W)) ≡ c)
  kept-own j zero    P W h = (λ p → trans (cong (λ r → find (Asks.parts (or-none r)) p) (find-drop (path j) W)) (sym (h refl p))) , cong (λ r → Asks.many (or-none r)) (find-drop (path j) W)
  kept-own j (suc c) P W h = (λ p → cong (λ r → find (Asks.parts (or-none r)) p) (find-put (path j) (asks (suc c) P) W)) , cong (λ r → Asks.many (or-none r)) (find-put (path j) (asks (suc c) P) W)

  kept-once : (j : Nat) (c : Nat) (P : Index (List Bool)) (W : Wishes) → kept-parts P ≡ c → kept-parts (Asks.parts (asks-of j (keep-asks (path j) (asks c P) W))) ≡ Asks.many (asks-of j (keep-asks (path j) (asks c P) W))
  kept-once j zero    P W h = trans (cong (λ r → kept-parts (Asks.parts (or-none r))) (find-drop (path j) W)) (sym (cong (λ r → Asks.many (or-none r)) (find-drop (path j) W)))
  kept-once j (suc c) P W h = trans (cong (λ r → kept-parts (Asks.parts (or-none r))) (find-put (path j) (asks (suc c) P) W)) (trans h (sym (cong (λ r → Asks.many (or-none r)) (find-put (path j) (asks (suc c) P) W))))

  -- All wishes, by one version and the others
  apart-from : (j : Nat) (W : Wishes) → all-wishes W ≡ Asks.many (asks-of j W) + all-wishes (drop (path j) W)
  apart-from j W = trans (total-drop Asks.many (path j) W) (cong (_+ all-wishes (drop (path j) W)) (by (find W (path j))))
    where
    by : (r : Maybe Asks) → of-maybe Asks.many r ≡ Asks.many (or-none r)
    by nothing  = refl
    by (just _) = refl

  kept-all : (j : Nat) (c : Nat) (P : Index (List Bool)) (W : Wishes) → all-wishes (keep-asks (path j) (asks c P) W) ≡ c + all-wishes (drop (path j) W)
  kept-all j zero    P W = refl
  kept-all j (suc c) P W = total-put Asks.many (path j) (asks (suc c) P) W

  kept-other : (j k : Nat) (K : Asks) (W : Wishes) → (path j ≡ path k → ⊥) → asks-of k (keep-asks (path j) K W) ≡ asks-of k W
  kept-other j k (asks zero P)    W d = cong or-none (find-drop-other (path j) (path k) W d)
  kept-other j k (asks (suc c) P) W d = cong or-none (find-put-other (path j) (path k) (asks (suc c) P) W d)

  -- No wish is counted, so none is there.
  none-there : (j : Nat) (p : Path) (ws : List Wish) → number j ws ≡ 0 → part-at j p ws ≡ nothing
  none-there j p []                 h = refl
  none-there j p (wish m i bs ∷ ws) h = by (j == i) h
    where
    by : (b : Bool) → length (askers-if b m (askers j ws)) ≡ 0 → the-part b (same-path? (path m) p) bs (part-at j p ws) ≡ nothing
    by true  ()
    by false h = none-there j p ws h

  less-one : (a b : Nat) → a ≡ suc b → a - 1 ≡ b
  less-one .(suc b) b refl = refl

shows-forget : (n j : Nat) (W : Wishes) (ws : List Wish) → Only-about n j ws → Pairs Apart ws → Shows W ws → Shows (forget j (path n) W) (without n ws)
shows-forget n j W ws O D (shows Z N U A) with find (Asks.parts (asks-of j W)) (path n) | Z j (path n)
... | nothing | e = shows (λ k p → trans (Z k p) (parts k p)) (λ k → trans (N k) (trans (without-number n k ws D) (cong (λ r → counts r + number k (without n ws)) (nowhere k)))) U
    (trans A (trans (without-length n j ws O D) (cong (λ r → counts r + length (without n ws)) (sym e))))
  where
  nowhere : (k : Nat) → part-at k (path n) ws ≡ nothing
  nowhere k = by (same-name? k j)
    where
    by : (k ≡ j) ⊎ (path k ≡ path j → ⊥) → part-at k (path n) ws ≡ nothing
    by (inl refl) = sym e
    by (inr d)    = trans (sym (without-other n j k (path n) ws O (λ _ q → d (cong path q)))) (without-own n k ws)
  parts : (k : Nat) (p : Path) → part-at k p ws ≡ part-at k p (without n ws)
  parts k p = by (same-path? (path n) p)
    where
    by : (path n ≡ p) ⊎ (path n ≡ p → ⊥) → part-at k p ws ≡ part-at k p (without n ws)
    by (inl refl) = trans (nowhere k) (sym (without-own n k ws))
    by (inr d)    = sym (without-other n j k p ws O (λ q _ → d q))
... | just bs | e = shows (λ k p → parts k p (same-name? j k)) (λ k → numbers k (same-name? j k)) (λ k → once k (same-name? j k)) all
  where
  K = asks-of j W
  P′ = drop (path n) (Asks.parts K)
  one-less-now : Asks.many K - 1 ≡ number j (without n ws)
  one-less-now = less-one (Asks.many K) (number j (without n ws)) (trans (N j) (trans (without-number n j ws D) (cong (λ r → counts r + number j (without n ws)) (sym e))))
  own : (p : Path) → find P′ p ≡ part-at j p (without n ws)
  own p = by (same-path? (path n) p)
    where
    by : (path n ≡ p) ⊎ (path n ≡ p → ⊥) → find P′ p ≡ part-at j p (without n ws)
    by (inl refl) = trans (find-drop (path n) (Asks.parts K)) (sym (without-own n j ws))
    by (inr d)    = trans (find-drop-other (path n) p (Asks.parts K) d) (trans (Z j p) (sym (without-other n j j p ws O (λ q _ → d q))))
  now = kept-own j (Asks.many K - 1) P′ W (λ z p → trans (own p) (none-there j p (without n ws) (trans (sym one-less-now) z)))
  parts : (k : Nat) (p : Path) → (j ≡ k) ⊎ (path j ≡ path k → ⊥) → find (Asks.parts (asks-of k (keep-asks (path j) (asks (Asks.many K - 1) P′) W))) p ≡ part-at k p (without n ws)
  parts k p (inl refl) = trans (fst now p) (own p)
  parts k p (inr d)    = trans (cong (λ K → find (Asks.parts K) p) (kept-other j k (asks (Asks.many K - 1) P′) W d)) (trans (Z k p) (sym (without-other n j k p ws O (λ _ q → d (cong path (sym q))))))
  numbers : (k : Nat) → (j ≡ k) ⊎ (path j ≡ path k → ⊥) → Asks.many (asks-of k (keep-asks (path j) (asks (Asks.many K - 1) P′) W)) ≡ number k (without n ws)
  numbers k (inl refl) = trans (snd now) one-less-now
  numbers k (inr d)    = trans (cong Asks.many (kept-other j k (asks (Asks.many K - 1) P′) W d)) (trans (N k) (trans (without-number n k ws D) (cong (λ r → counts r + number k (without n ws)) (trans (sym (without-other n j k (path n) ws O (λ _ q → d (cong path (sym q))))) (without-own n k ws)))))

  C = Asks.many K - 1
  -- The session's part is one of them.
  one-part : kept-parts (Asks.parts K) ≡ suc (kept-parts P′)
  one-part = trans (total-drop (λ _ → 1) (path n) (Asks.parts K)) (cong (λ r → of-maybe (λ _ → 1) r + kept-parts P′) (trans (Z j (path n)) (sym e)))
  once : (k : Nat) → (j ≡ k) ⊎ (path j ≡ path k → ⊥) → kept-parts (Asks.parts (asks-of k (keep-asks (path j) (asks C P′) W))) ≡ Asks.many (asks-of k (keep-asks (path j) (asks C P′) W))
  once k (inl refl) = kept-once j C P′ W (sym (less-one (Asks.many K) (kept-parts P′) (trans (sym (U j)) one-part)))
  once k (inr d)    = subst (λ V → kept-parts (Asks.parts V) ≡ Asks.many V) (sym (kept-other j k (asks C P′) W d)) (U k)
  many-is : Asks.many K ≡ suc C
  many-is = trans (trans (sym (U j)) one-part) (cong suc (sym (less-one (Asks.many K) (kept-parts P′) (trans (sym (U j)) one-part))))
  all : all-wishes (keep-asks (path j) (asks C P′) W) ≡ length (without n ws)
  all = trans (kept-all j C P′ W) (one-off (trans (cong (_+ all-wishes (drop (path j) W)) (sym many-is)) (trans (sym (apart-from j W)) (trans A (trans (without-length n j ws O D) (cong (λ r → counts r + length (without n ws)) (sym e)))))))
    where
    one-off : {a b : Nat} → suc a ≡ suc b → a ≡ b
    one-off q = cong (_- 1) q

shows-remember : (n j : Nat) (bs : List Bool) (W : Wishes) (ws : List Wish) → All (λ w → (n == Wish.who w) ≡ false) ws → Shows W ws → Shows (remember j (path n) bs W) (wish n j bs ∷ ws)
shows-remember n j bs W ws O (shows Z N U A) = shows (λ k p → parts k p (same-name? j k)) (λ k → numbers k (same-name? j k)) (λ k → once k (same-name? j k))
    (trans (kept-all j C P′ W) (cong suc (trans (sym (apart-from j W)) A)))
  where
  K = asks-of j W
  P′ = put (path n) bs (Asks.parts K)
  C = suc (Asks.many K)
  -- No part was there under this name.
  one-new : kept-parts P′ ≡ C
  one-new = trans (total-put (λ _ → 1) (path n) bs (Asks.parts K)) (cong suc (trans (sym (trans (total-drop (λ _ → 1) (path n) (Asks.parts K)) (cong (λ r → of-maybe (λ _ → 1) r + kept-parts (drop (path n) (Asks.parts K))) (trans (Z j (path n)) (part-none n j ws O))))) (U j)))
  once : (k : Nat) → (j ≡ k) ⊎ (path j ≡ path k → ⊥) → kept-parts (Asks.parts (asks-of k (keep-asks (path j) (asks C P′) W))) ≡ Asks.many (asks-of k (keep-asks (path j) (asks C P′) W))
  once k (inl refl) = kept-once j C P′ W one-new
  once k (inr d)    = subst (λ V → kept-parts (Asks.parts V) ≡ Asks.many V) (sym (kept-other j k (asks C P′) W d)) (U k)
  now = kept-own j (suc (Asks.many K)) P′ W (λ ())
  parts : (k : Nat) (p : Path) → (j ≡ k) ⊎ (path j ≡ path k → ⊥) → find (Asks.parts (asks-of k (keep-asks (path j) (asks (suc (Asks.many K)) P′) W))) p ≡ part-at k p (wish n j bs ∷ ws)
  parts k p (inl refl) = trans (fst now p) (by (same-path? (path n) p))
    where
    by : (path n ≡ p) ⊎ (path n ≡ p → ⊥) → find P′ p ≡ part-at j p (wish n j bs ∷ ws)
    by (inl refl) = trans (find-put (path n) bs (Asks.parts K)) (sym (trans (yes (path n) (j == j) bs _) (cong (λ b → the-part b (inl {A = path n ≡ path n} {B = path n ≡ path n → ⊥} refl) bs (part-at j (path n) ws)) (==-self j))))
    by (inr d)    = trans (find-put-other (path n) p bs (Asks.parts K) d) (trans (Z j p) (sym (no (path n) p (j == j) bs _ d)))
  parts k p (inr d) = trans (cong (λ K → find (Asks.parts K) p) (kept-other j k (asks (suc (Asks.many K)) P′) W d)) (trans (Z k p) (sym (cong (λ b → the-part b (same-path? (path n) p) bs (part-at k p ws)) (not-same k j (λ q → d (cong path (sym q)))))))
  numbers : (k : Nat) → (j ≡ k) ⊎ (path j ≡ path k → ⊥) → Asks.many (asks-of k (keep-asks (path j) (asks (suc (Asks.many K)) P′) W)) ≡ number k (wish n j bs ∷ ws)
  numbers k (inl refl) = trans (snd now) (trans (cong suc (N j)) (sym (cong (λ b → length (askers-if b n (askers j ws))) (==-self j))))
  numbers k (inr d)    = trans (cong Asks.many (kept-other j k (asks (suc (Asks.many K)) P′) W d)) (trans (N k) (sym (cong (λ b → length (askers-if b n (askers k ws))) (not-same k j (λ q → d (cong path (sym q)))))))

shows-beyond : (j : Nat) (W : Wishes) (ws : List Wish) → Shows W ws → Shows (forget-all (just j) W) (beyond j ws)
shows-beyond j W ws (shows Z N U A) = shows (λ k p → parts k p (same-name? j k)) (λ k → numbers k (same-name? j k)) (λ k → once k (same-name? j k))
    (+-cancel (number j ws) (trans (cong (_+ all-wishes (drop (path j) W)) (sym (N j))) (trans (sym (apart-from j W)) (trans A (beyond-length j ws)))))
  where
  other : (k : Nat) → (path j ≡ path k → ⊥) → asks-of k (drop (path j) W) ≡ asks-of k W
  other k d = cong or-none (find-drop-other (path j) (path k) W d)
  once : (k : Nat) → (j ≡ k) ⊎ (path j ≡ path k → ⊥) → kept-parts (Asks.parts (asks-of k (drop (path j) W))) ≡ Asks.many (asks-of k (drop (path j) W))
  once k (inl refl) = subst (λ r → kept-parts (Asks.parts (or-none r)) ≡ Asks.many (or-none r)) (sym (find-drop (path j) W)) refl
  once k (inr d)    = subst (λ V → kept-parts (Asks.parts V) ≡ Asks.many V) (sym (other k d)) (U k)
  parts : (k : Nat) (p : Path) → (j ≡ k) ⊎ (path j ≡ path k → ⊥) → find (Asks.parts (asks-of k (drop (path j) W))) p ≡ part-at k p (beyond j ws)
  parts k p (inl refl) = trans (cong (λ r → find (Asks.parts (or-none r)) p) (find-drop (path j) W)) (sym (fst (beyond-own j ws) p))
  parts k p (inr d)    = trans (cong (λ K → find (Asks.parts K) p) (other k d)) (trans (Z k p) (sym (fst (beyond-other j k ws (λ q → d (cong path (sym q)))) p)))
  numbers : (k : Nat) → (j ≡ k) ⊎ (path j ≡ path k → ⊥) → Asks.many (asks-of k (drop (path j) W)) ≡ number k (beyond j ws)
  numbers k (inl refl) = trans (cong (λ r → Asks.many (or-none r)) (find-drop (path j) W)) (sym (snd (beyond-own j ws)))
  numbers k (inr d)    = trans (cong Asks.many (other k d)) (trans (N k) (sym (snd (beyond-other j k ws (λ q → d (cong path (sym q)))))))
