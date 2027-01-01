{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37S, theorems about the queues and one answer, for any ledger. If each queue says what CA37D reads from the ledger for its region, and in the order of the regions,
-- then it is so again after the answer (`renewed-right`). The queues of the other regions weren't touched for that.
--   And what is chosen from such queues is what CA37D's certificate chooses (`chosen-right`).
module CA37S.Stay where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose)
open import CA13H.Language using (Var)
open import CA15C.Finite using (size)
open import CA29D.Forest using (Family ; at)
open import CA30E.Grow using (everyone ; same)
open import CA30R.Ledger using (Ledger ; high ; look ; pair-solved ; triple-solved)
open import CA30R.Spend using (Question ; pair ; triple)
open import CA32D.Many using (Choice)
open import CA33D.Classes using (is-zero)
open import CA33F.Tail using (Known ; known ; ledger ; beyond ; asked ; worth)
open import CA34H.Cliques using (apart ; names)
open import CA34K.Once using (Each)
open import CA35K.Record using (store)
open import CA35S.Probes using (Look ; told ; probe)
open import CA35S.Triples using (Place ; look-for)
open import CA36D.Regions
open import CA36D.Split using (one-if ; times ; in-all ; exactly-once)
open import CA36S.Kept using (is-in ; has-all)
open import CA36S.Mixed using (cong₂ ; both-yes)
open import CA36S.Right using (Answer-to)
open import CA36S.Writes using (On ; Within ; part-same ; pair-elsewhere ; store-elsewhere)
open import CA37D.Own using (same-self ; Single ; part-of ; back-asked ; payer)
open import CA37D.Turns
open import CA37L.Answers using (high-triple ; high-pair ; empty-pair ; now)
open import CA37S.Queues

private variable
  A B : Set
  m n : Nat

private
  differ : {b : Bool} → b ≡ true → b ≡ false → A
  differ {b = true}  _ ()
  differ {b = false} ()

  same-eq : (a b : Var n) → same a b ≡ true → a ≡ b
  same-eq {suc n} (inl _) (inl _) e = refl
  same-eq {suc n} (inl _) (inr _) ()
  same-eq {suc n} (inr _) (inl _) ()
  same-eq {suc n} (inr a) (inr b) e = cong inr (same-eq a b e)

------------------------------------------------------------------------
-- 1. Lists of members

Is-there : Maybe A → Set
Is-there nothing  = ⊥
Is-there (just _) = ⊤

private
  not-there : {w : Maybe A} → w ≡ nothing → Is-there w → ⊥
  not-there e i = subst Is-there e i

the-same-right : (h g : Region n) → Is-there (the-same h g) → h ≡ g
the-same-right []      []      _ = refl
the-same-right []      (_ ∷ _) ()
the-same-right (_ ∷ _) []      ()
the-same-right (a ∷ h) (b ∷ g) i with same a b | same-eq a b
the-same-right (a ∷ h) (b ∷ g) () | false | _
the-same-right (a ∷ h) (b ∷ g) i  | true  | e with the-same h g | the-same-right h g
the-same-right (a ∷ h) (b ∷ g) i  | true  | e | just _  | r = cong₂ _∷_ (e refl) (r tt)
the-same-right (a ∷ h) (b ∷ g) () | true  | e | nothing | _

other-list : (h g : Region n) → (h ≡ g → ⊥) → the-same h g ≡ nothing
other-list h g no with the-same h g | the-same-right h g
... | nothing | _ = refl
... | just _  | r = ⊥-elim (no (r tt))

place-past : (h k : Region n) (q : Place (size k)) (hs : List (Held n)) → the-same k h ≡ nothing → place-of h (held k q ∷ hs) ≡ place-of h hs
place-past h k q hs e with the-same k h | e
... | nothing | _  = refl
... | just _  | ()

place-here : (h k : Region n) (q : Place (size k)) (hs js : List (Held n)) → place-of h hs ≡ place-of h js → place-of h (held k q ∷ hs) ≡ place-of h (held k q ∷ js)
place-here h k q hs js e with the-same k h
... | nothing = e
... | just _  = refl

-- What is remembered of one region doesn't touch the place of another one.
place-stays : (g : Region n) (p : Place (size g)) (h : Region n) → (h ≡ g → ⊥) → meeting h g ≡ false → (hs : List (Held n)) → place-of h (remember g p hs) ≡ place-of h hs
place-stays {n} g p h no apart-from hs = trans (place-past h g p (rest (remember g p hs)) (other-list g h λ e → no (sym e))) (go hs)
  where
  rest : List (Held n) → List (Held n)
  rest []       = []
  rest (_ ∷ hs) = hs
  go : (hs : List (Held n)) → place-of h (rest (remember g p hs)) ≡ place-of h hs
  go []              = refl
  go (held k q ∷ hs) = by (meeting k g) refl
    where
    by : (d : Bool) → meeting k g ≡ d → place-of h (choose d (rest (remember g p hs)) (held k q ∷ rest (remember g p hs))) ≡ place-of h (held k q ∷ hs)
    by true  e = trans (go hs) (sym (place-past h k q hs (other-list k h λ f → differ (subst (λ k → meeting k g ≡ true) f e) apart-from)))
    by false _ = place-here h k q _ _ (go hs)

private
  there : (a : Var n) (g : Region n) → is-one-of a g ≡ true → Σ Nat λ k → times a g ≡ suc k
  there a []      ()
  there a (b ∷ g) e = by (same a b) refl e
    where
    by : (c : Bool) → same a b ≡ c → choose c true (is-one-of a g) ≡ true → Σ Nat λ k → one-if (same a b) + times a g ≡ suc k
    by true  d _ = times a g , cong (λ c → one-if c + times a g) d
    by false d f = let k , r = there a g f in k , trans (cong (λ c → one-if c + times a g) d) r

  common : (h g : Region n) → meeting h g ≡ true → Σ (Var n) λ a → (is-one-of a h ≡ true) × (is-one-of a g ≡ true)
  common []      g ()
  common (a ∷ h) g e = by (is-one-of a g) refl e
    where
    by : (c : Bool) → is-one-of a g ≡ c → choose c true (meeting h g) ≡ true → Σ _ λ b → (is-one-of b (a ∷ h) ≡ true) × (is-one-of b g ≡ true)
    by true  d _ = a , cong (λ c → choose c true (is-one-of a h)) (same-self a) , d
    by false _ f = let b , i , j = common h g f in b , later (same b a) i , j
      where
      later : (c : Bool) {d : Bool} → d ≡ true → choose c true d ≡ true
      later true  _ = refl
      later false i = i

  sum-one : (k l : Nat) → suc k + l ≡ 1 → l ≡ 0
  sum-one zero    zero    _ = refl
  sum-one zero    (suc l) ()
  sum-one (suc k) l       ()

  none-in : (a : Var n) (gs : List (Region n)) (g : Region n) → g ∈ gs → in-all a gs ≡ 0 → times a g ≡ 0
  none-in a (h ∷ gs) _ (inl refl) e = first (times a h) e
    where
    first : (k : Nat) {l : Nat} → k + l ≡ 0 → k ≡ 0
    first zero    _  = refl
    first (suc k) ()
  none-in a (h ∷ gs) g (inr i) e = none-in a gs g i (second (times a h) e)
    where
    second : (k : Nat) {l : Nat} → k + l ≡ 0 → l ≡ 0
    second zero    e  = e
    second (suc k) ()

  no-zero : {k l : Nat} {A : Set} → k ≡ suc l → k ≡ 0 → A
  no-zero refl ()

-- A member is in one region only.
only-one : (a : Var n) (gs : List (Region n)) (g h : Region n) → in-all a gs ≡ 1 → g ∈ gs → h ∈ gs → Σ Nat (λ k → times a g ≡ suc k) → Σ Nat (λ k → times a h ≡ suc k) → h ≡ g
only-one a (f ∷ gs) _ _ e (inl refl) (inl refl) _       _       = refl
only-one a (f ∷ gs) _ h e (inl refl) (inr j)    (k , c) (_ , d) = no-zero d (none-in a gs h j (sum-one k _ (trans (cong (_+ in-all a gs) (sym c)) e)))
only-one a (f ∷ gs) g _ e (inr i)    (inl refl) (_ , c) (k , d) = no-zero c (none-in a gs g i (sum-one k _ (trans (cong (_+ in-all a gs) (sym d)) e)))
only-one a (f ∷ gs) g h e (inr i)    (inr j)    c       d       = by (times a f) refl
  where
  by : (k : Nat) → times a f ≡ k → h ≡ g
  by zero    z = only-one a gs g h (trans (cong (_+ in-all a gs) (sym z)) e) i j c d
  by (suc k) z = no-zero (snd c) (none-in a gs g i (sum-one k _ (trans (cong (_+ in-all a gs) (sym z)) e)))

-- Two regions of one ledger have no member in common.
no-meeting : (t : Ledger n) (g h : Region n) → g ∈ regions t → h ∈ regions t → (h ≡ g → ⊥) → meeting h g ≡ false
no-meeting t g h i j no = by (meeting h g) refl
  where
  by : (c : Bool) → meeting h g ≡ c → c ≡ false
  by false _ = refl
  by true  e = let a , k , l = common h g e in ⊥-elim (no (only-one a (regions t) g h (exactly-once t a) i j (there a g l) (there a h k)))

------------------------------------------------------------------------
-- 2. The partition

module _ {t u : Ledger n} (h : (x y : Var n) → apart u x y ≡ apart t x y) where

  private
    from-alike : (i : Var n) (g : List (Var n)) → from-all u i g ≡ from-all t i g
    from-alike i []      = refl
    from-alike i (m ∷ g) = cong₂ (λ p q → choose p q false) (h m i) (from-alike i g)

    grow-alike : (i : Var n) (gs : List (List (Var n))) → grow u i gs ≡ grow t i gs
    grow-alike i []       = refl
    grow-alike i (g ∷ gs) = cong₂ (beside g) (from-alike i g) (grow-alike i gs)

  regions-alike : (ms : List (Var n)) → regions-of u ms ≡ regions-of t ms
  regions-alike []       = refl
  regions-alike (i ∷ ms) = trans (cong (λ gs → with-own (grow u i gs)) (regions-alike ms)) (cong with-own (grow-alike i (regions-of t ms)))

store-alike : (t : Ledger n) (v : Nat) (os : _) (x y : Var n) → apart (store t v os) x y ≡ apart t x y
store-alike t v []                 x y = refl
store-alike t v ((a , b , c) ∷ os) x y = trans (store-alike (triple-solved t a b c v) v os x y) (cong is-zero (high-triple t a b c v x y))

-- A pair that isn't empty changes nothing here.
pair-alike : (t : Ledger n) (a b : Var n) (v : Nat) → apart t a b ≡ false → apart t b a ≡ false → apart (pair-solved t a b v) a b ≡ false → (x y : Var n) → apart (pair-solved t a b v) x y ≡ apart t x y
pair-alike t a b zero    c d f x y = differ (fst (now (empty-pair t a b))) f
pair-alike t a b (suc v) c d f x y = trans (cong is-zero (high-pair t a b (suc v) x y)) (by (same b x) (same a y) (same a x) (same b y) refl refl refl refl)
  where
  by : (p q r s : Bool) → same b x ≡ p → same a y ≡ q → same a x ≡ r → same b y ≡ s →
       is-zero (choose (choose p q false) (suc v) (choose (choose r s false) (suc v) (high (look t x y)))) ≡ apart t x y
  by true  true  _     _     e g _ _ = trans (sym d) (cong₂ (apart t) (same-eq b x e) (same-eq a y g))
  by true  false true  true  _ _ e g = trans (sym c) (cong₂ (apart t) (same-eq a x e) (same-eq b y g))
  by true  false true  false _ _ _ _ = refl
  by true  false false _     _ _ _ _ = refl
  by false _     true  true  _ _ e g = trans (sym c) (cong₂ (apart t) (same-eq a x e) (same-eq b y g))
  by false _     true  false _ _ _ _ = refl
  by false _     false _     _ _ _ _ = refl

------------------------------------------------------------------------
-- 3. The queues after an answer

private
  map-members : (which : {m : Nat} → Choice m) (ns : Family Nat n) (t : Known n) (hs : List (Held n)) (gs : List (Region n)) → map-list members (map-list (new-queue which ns t hs) gs) ≡ gs
  map-members which ns t hs []       = refl
  map-members which ns t hs (g ∷ gs) = cong (g ∷_) (map-members which ns t hs gs)

  map-alike : {f g : A → B} → ((a : A) → f a ≡ g a) → (as : List A) → map-list f as ≡ map-list g as
  map-alike h []       = refl
  map-alike h (a ∷ as) = cong₂ _∷_ (h a) (map-alike h as)

  within-self : (g : Region n) → Within g (as-family g)
  within-self (a ∷ g) (inl _) = cong (λ c → choose c true (is-in g a)) (same-self a)
  within-self (a ∷ g) (inr i) = by (same (at (as-family g) i) a)
    where
    by : (c : Bool) → choose c true (is-in g (at (as-family g) i)) ≡ true
    by true  = refl
    by false = within-self g i

  equal-right : (a b : Nat) → equal a b ≡ true → a ≡ b
  equal-right zero    zero    _ = refl
  equal-right zero    (suc b) ()
  equal-right (suc a) zero    ()
  equal-right (suc a) (suc b) e = cong suc (equal-right a b e)

-- Another region says the same as before.
elsewhere : (q : Question n) (t u : Ledger n) → Answer-to q t u → (g : Region n) → has-all g q ≡ false → On t u g
elsewhere (pair a b)     t _ (v , refl)          g h = pair-elsewhere t a b v g h
elsewhere (triple a b c) t _ (v , os , refl , e) g h = store-elsewhere t v os g (e g h)

module _ (which : {m : Nat} → Choice m) (ns : Family Nat n) (t u : Known n) (js : List (Held n)) (g : Region n) where

  found-past : (w : Queue n) (ws : List (Queue n)) → the-same (members w) g ≡ nothing → found which ns t u js g (w ∷ ws) ≡ found which ns t u js g ws
  found-past (queue h k x) ws e with the-same h g | e
  ... | nothing | _  = refl
  ... | just _  | ()

  found-here : (w : Queue n) (ws : List (Queue n)) → Is-there (the-same (members w) g) → found which ns t u js g (w ∷ ws) ≡ counted-anew which ns t u js (same-counts which ns t u) w
  found-here (queue h k x) ws i with the-same h g
  ... | just _  = refl
  found-here (queue h k x) ws () | nothing

module _ (which : {m : Nat} → Choice m) (ns : Family Nat n) (t u : Known n) (hs js : List (Held n)) (q : Question n) (ans : Answer-to q (ledger t) (ledger u)) where

  private
    old = new-queue which ns t hs
    new-one = new-queue which ns u js

    same-known : (g : Region n) → has-all g q ≡ false → same-counts which ns t u ≡ true → part-of t (as-family g) ≡ part-of u (as-family g)
    same-known g h e = let a , b = both-yes _ _ e in
      trans (cong (λ l → known l (beyond t) (asked t)) (sym (part-same (elsewhere q (ledger t) (ledger u) ans g h) (as-family g) (within-self g))))
            (cong₂ (known (part (ledger u) (as-family g))) (equal-right _ _ a) (equal-right _ _ b))

    stays : (g : Region n) → has-all g q ≡ false → place-of g js ≡ place-of g hs → (c : Bool) → same-counts which ns t u ≡ c → counted-anew which ns t u js c (old g) ≡ new-one g
    stays g h p true  e = cong₂ (λ own p → queue g (limits-at which (its-numbers which ns g) (ledger own)) (next-at which ns g own p)) (same-known g h e) (sym p)
    stays g h p false _ = cong (λ l → queue g (limits-at which (its-numbers which ns g) l) (next-at which ns g (part-of u (as-family g)) (place-of g js)))
      (sym (part-same (elsewhere q (ledger t) (ledger u) ans g h) (as-family g) (within-self g)))

    found-right : (rs : List (Region n)) (g : Region n) → has-all g q ≡ false → (g ∈ rs → place-of g js ≡ place-of g hs) → found which ns t u js g (map-list old rs) ≡ new-one g
    found-right []       g h p = refl
    found-right (r ∷ rs) g h p = by (the-same r g) refl
      where
      by : (m : Maybe (size r ≡ size g)) → the-same r g ≡ m → found which ns t u js g (map-list old (r ∷ rs)) ≡ new-one g
      by nothing  e = trans (found-past which ns t u js g (old r) (map-list old rs) e) (found-right rs g h λ i → p (inr i))
      by (just _) e = trans (found-here which ns t u js g (old r) (map-list old rs) (there-is e)) (at-same r (the-same-right r g (there-is e)))
        where
        there-is : {m : Maybe A} {a : A} → m ≡ just a → Is-there m
        there-is refl = tt
        at-same : (r : Region n) → r ≡ g → counted-anew which ns t u js (same-counts which ns t u) (old r) ≡ new-one g
        at-same _ refl = stays g h (p (inl (the-same-right r g (there-is e)))) (same-counts which ns t u) refl

    regions-stay : regions-now which ns t u js q (all-queues which ns t hs) ≡ regions (ledger u)
    regions-stay = by q ans
      where
      by : (q : Question n) → Answer-to q (ledger t) (ledger u) → regions-now which ns t u js q (all-queues which ns t hs) ≡ regions (ledger u)
      by (triple a b c) (v , os , e , _) = trans (map-members which ns t hs (regions (ledger t))) (sym (trans (cong regions e) (regions-alike (store-alike (ledger t) v os) (names (everyone n)))))
      by (pair a b)     (v , e)          = on (apart (ledger t) a b) (apart (ledger t) b a) (apart (ledger u) a b) refl refl refl
        where
        on : (c d f : Bool) → apart (ledger t) a b ≡ c → apart (ledger t) b a ≡ d → apart (ledger u) a b ≡ f →
             choose (choose c true (choose d true f)) (regions (ledger u)) (map-list members (all-queues which ns t hs)) ≡ regions (ledger u)
        on true  _     _     _ _ _ = refl
        on false true  _     _ _ _ = refl
        on false false true  _ _ _ = refl
        on false false false c d f = trans (map-members which ns t hs (regions (ledger t))) (sym (trans (cong regions e) (regions-alike (pair-alike (ledger t) a b v c d (trans (sym (cong (λ l → apart l a b) e)) f)) (names (everyone n)))))

  -- The other regions have their place as before.
  Places-stay : Set
  Places-stay = (g : Region n) → g ∈ regions (ledger t) → has-all g q ≡ false → place-of g js ≡ place-of g hs

  renewed-right : Places-stay → after-answer which ns t u js q (all-queues which ns t hs) ≡ all-queues which ns u js
  renewed-right P = trans (cong (map-list (renewed which ns t u js q (all-queues which ns t hs))) regions-stay) (map-alike one-by-one (regions (ledger u)))
    where
    one-by-one : (g : Region n) → renewed which ns t u js q (all-queues which ns t hs) g ≡ new-one g
    one-by-one g = by (has-all g q) refl
      where
      by : (c : Bool) → has-all g q ≡ c → choose c (new-one g) (found which ns t u js g (all-queues which ns t hs)) ≡ new-one g
      by true  _ = refl
      by false h = found-right (regions (ledger t)) g h λ i → P g i h

------------------------------------------------------------------------
-- 4. What is chosen

private
  put-mapped : (f : B → Nat) (h : A → B) (a : A) (bs : List A) → put f (h a) (map-list h bs) ≡ map-list h (put (λ a → f (h a)) a bs)
  put-mapped f h a []       = refl
  put-mapped f h a (b ∷ bs) = by (f (h a) ≤ᵇ f (h b))
    where
    by : (c : Bool) → choose c (h a ∷ h b ∷ map-list h bs) (h b ∷ put f (h a) (map-list h bs)) ≡ map-list h (choose c (a ∷ b ∷ bs) (b ∷ put (λ a → f (h a)) a bs))
    by true  = refl
    by false = cong (h b ∷_) (put-mapped f h a bs)

  order-mapped : (f : B → Nat) (h : A → B) (as : List A) → in-order f (map-list h as) ≡ map-list h (in-order (λ a → f (h a)) as)
  order-mapped f h []       = refl
  order-mapped f h (a ∷ as) = trans (cong (put f (h a)) (order-mapped f h as)) (put-mapped f h a (in-order (λ a → f (h a)) as))

module _ (which : {m : Nat} → Choice m) (policy : Policy) (ns : Family Nat n) (t : Known n) (s : Turns n) where

  -- Both stop, or both ask the same and stand at the same place afterwards.
  Chooses : Look (worth ns) (Turns n) (All-done which policy ns) t → Chosen n → Set
  Chooses (told _)       nobody      = ⊤
  Chooses (probe q _ s′) (this p r′) = (q ≡ p) × (s′ ≡ r′)
  Chooses _              _           = ⊥

  private
    hs = places s
    new = new-queue which ns t hs

    Takes : {gs : List (Region n)} → Turn which policy ns t gs → Chosen n → Set
    Takes (none _)              nobody      = ⊤
    Takes (turn _ g _ _ _ q _ p) (this r r′) = (back-asked (as-family g) q ≡ r) × (turns (whole s) (book (at (as-family g) (payer q)) (booked s)) (remember g p hs) ≡ r′)
    Takes _                     _           = ⊥

    takes-first : (gs : List (Region n)) (S : Each Single gs) → Takes (next-turn which policy ns t hs gs S) (first-open s (map-list new gs))
    takes-first []       _        = tt
    takes-first (g ∷ gs) (o , S) with asks-next which (its-numbers which ns g) (part-of t (as-family g)) (place-of g hs)
    ... | asks q e p = refl , refl
    ... | done d     with next-turn which policy ns t hs gs S | first-open s (map-list new gs) | takes-first gs S
    ...   | none _               | nobody   | r = tt
    ...   | turn _ _ _ _ _ _ _ _ | this _ _ | r = r
    ...   | none _               | this _ _ | ()
    ...   | turn _ _ _ _ _ _ _ _ | nobody   | ()

    in-the-whole-right : Chooses (from-whole which policy ns t s (look-for ns t (whole s))) (in-the-whole policy ns t s)
    in-the-whole-right with look-for ns t (whole s)
    ... | told _      = tt
    ... | probe _ _ _ = refl , refl

    from-turn-right : (k l : Region n) (ks : List (Region n)) (e : regions (ledger t) ≡ k ∷ l ∷ ks) (w : Turn which policy ns t (ranked which policy ns t s (k ∷ l ∷ ks))) (c : Chosen n) →
                      Takes w c → Chooses (from-turn which policy ns t s k l ks e w) c
    from-turn-right k l ks e (none _)                 nobody      r = tt
    from-turn-right k l ks e (none _)                 (this _ _) ()
    from-turn-right k l ks e (turn _ _ _ _ _ _ _ _) (this _ _) r = r
    from-turn-right k l ks e (turn _ _ _ _ _ _ _ _) nobody      ()

    among-right : (gs : List (Region n)) (e : regions (ledger t) ≡ gs) → Chooses (ask-among which policy ns t s gs e) (chosen policy ns t s (map-list new gs))
    among-right []                e = in-the-whole-right
    among-right (_ ∷ [])          e = in-the-whole-right
    among-right gs@(k ∷ l ∷ ks) e = from-turn-right k l ks e (next-turn which policy ns t hs rs S) (first-open s (ranked-queues policy s (map-list new gs)))
      (subst (λ ws → Takes (next-turn which policy ns t hs rs S) (first-open s ws)) (sym (order-mapped (λ w → rank policy (booked s) (members w)) new gs)) (takes-first rs S))
      where
      rs = ranked which policy ns t s gs
      S  = each-in-order (rank policy (booked s)) gs (subst (Each Single) e (singles which policy ns t))

  chosen-right : Chooses (ask-by-region which policy ns t s) (chosen policy ns t s (all-queues which ns t hs))
  chosen-right = among-right (regions (ledger t)) refl
