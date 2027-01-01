{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37D, the theorems about what was paid for whom, and about whose turn it is.
--
-- * Whatever the regions are, what they have paid adds up to the number of probes. So a split loses nothing and counts nothing twice.
-- * A region that is cut into parts passes on just what it has paid.
-- * A payment is booked to the region that asked, and to no other.
-- * Each region with a lower rank than the one that asks is done. In a rotation the one that asks has paid no more than any other that isn't done.
-- * The last part is for any certificate: what each probe keeps of the certificate's place, the client keeps.

module CA37D.Accounts where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; +-assoc ; +-comm)
open import CA13H.Language using (Var)
open import CA15C.Finite using (size)
open import CA29D.Forest using (Family ; at)
open import CA30E.Grow using (everyone ; same)
open import CA30R.Ledger using (Ledger ; Limits)
open import CA30R.Spend using (pair ; triple)
open import CA31E.Resume using (meets)
open import CA31R.Client
open import CA32D.Many using (Choice)
open import CA33F.Tail using (Known ; ledger ; Asked ; plain ; wanted ; worth)
open import CA34H.Cliques using (names)
open import CA34K.Once using (Each ; each-map)
open import CA35S.Probes
open import CA36D.Regions using (regions ; as-family)
open import CA36D.Split using (one-if ; times ; in-all ; once-each ; exactly-once ; its-region)
open import CA35S.Triples using (Place ; Told ; look-for)
open import CA37D.Own using (same-self ; Single ; back-asked ; payer)
open import CA37D.Turns

private variable
  A : Set
  m n : Nat

------------------------------------------------------------------------
-- 1. Sums over lists with the same members

paid-by-all : Family Nat n → List (Region n) → Nat
paid-by-all c []       = 0
paid-by-all c (g ∷ gs) = paid-for c g + paid-by-all c gs

private
  together : List (Region n) → Region n
  together []       = []
  together (g ∷ gs) = g ++ together gs

  paid-both : (c : Family Nat n) (g h : Region n) → paid-for c (g ++ h) ≡ paid-for c g + paid-for c h
  paid-both c []      h = refl
  paid-both c (a ∷ g) h = trans (cong (at c a +_) (paid-both c g h)) (sym (+-assoc (at c a) (paid-for c g) (paid-for c h)))

  paid-together : (c : Family Nat n) (gs : List (Region n)) → paid-for c (together gs) ≡ paid-by-all c gs
  paid-together c []       = refl
  paid-together c (g ∷ gs) = trans (paid-both c g (together gs)) (cong (paid-for c g +_) (paid-together c gs))

  times-both : (a : Var n) (g h : Region n) → times a (g ++ h) ≡ times a g + times a h
  times-both a []      h = refl
  times-both a (b ∷ g) h = trans (cong (one-if (same a b) +_) (times-both a g h)) (sym (+-assoc (one-if (same a b)) (times a g) (times a h)))

  times-together : (a : Var n) (gs : List (Region n)) → times a (together gs) ≡ in-all a gs
  times-together a []       = refl
  times-together a (g ∷ gs) = trans (times-both a g (together gs)) (cong (times a g +_) (times-together a gs))

  -- Without the newest member, and under the names that the others had before
  older : Region (suc n) → Region n
  older []          = []
  older (inl _ ∷ g) = older g
  older (inr a ∷ g) = a ∷ older g

  times-older : (a : Var n) (g : Region (suc n)) → times a (older g) ≡ times (inr a) g
  times-older a []          = refl
  times-older a (inl _ ∷ g) = times-older a g
  times-older a (inr b ∷ g) = cong (one-if (same a b) +_) (times-older a g)

  so-often : Nat → Nat → Nat
  so-often zero    x = 0
  so-often (suc k) x = x + so-often k x

  swapped : (a b c : Nat) → a + (b + c) ≡ b + (a + c)
  swapped a b c = trans (sym (+-assoc a b c)) (trans (cong (_+ c) (+-comm a b)) (+-assoc b a c))

  newest-apart : (c : Family Nat n) (x : Nat) (g : Region (suc n)) → paid-for (c , x) g ≡ so-often (times {suc n} (inl tt) g) x + paid-for c (older g)
  newest-apart c x []          = refl
  newest-apart c x (inl _ ∷ g) = trans (cong (x +_) (newest-apart c x g)) (sym (+-assoc x (so-often (times (inl tt) g) x) (paid-for c (older g))))
  newest-apart c x (inr a ∷ g) = trans (cong (at c a +_) (newest-apart c x g)) (swapped (at c a) (so-often (times (inl tt) g) x) (paid-for c (older g)))

  -- Only how often each member is there matters.
  same-members : (c : Family Nat n) (g h : Region n) → ((a : Var n) → times a g ≡ times a h) → paid-for c g ≡ paid-for c h
  same-members {zero}  _       []      []      _ = refl
  same-members {zero}  _       (() ∷ _)
  same-members {zero}  _       []      (() ∷ _)
  same-members {suc n} (c , x) g h e = trans (newest-apart c x g) (trans (trans (cong (λ k → so-often k x + paid-for c (older g)) (e (inl tt)))
    (cong (so-often (times (inl tt) h) x +_) (same-members c (older g) (older h) λ a → trans (times-older a g) (trans (e (inr a)) (sym (times-older a h)))))) (sym (newest-apart c x h)))

------------------------------------------------------------------------
-- 2. A split

-- A region is cut into these parts: each of its members is in one of them, and nothing else is.
Cut-into : Region n → List (Region n) → Set
Cut-into {n} g ks = (a : Var n) → times a g ≡ in-all a ks

passed-on : (c : Family Nat n) (g : Region n) (ks : List (Region n)) → Cut-into g ks → paid-by-all c ks ≡ paid-for c g
passed-on c g ks h = trans (sym (paid-together c ks)) (sym (same-members c g (together ks) λ a → trans (h a) (sym (times-together a ks))))

all-paid : Family Nat n → Nat
all-paid {n} c = paid-for c (names (everyone n))

-- For the regions of any ledger
nothing-lost : (t : Ledger n) (c : Family Nat n) → paid-by-all c (regions t) ≡ all-paid c
nothing-lost {n} t c = passed-on c (names (everyone n)) (regions t) λ a → trans (once-each n a) (sym (exactly-once t a))

------------------------------------------------------------------------
-- 3. One payment more

private
  booked-at : (a b : Var n) (c : Family Nat n) → at (book a c) b ≡ one-if (same a b) + at c b
  booked-at {suc n} (inl _) (inl _) c       = refl
  booked-at {suc n} (inl _) (inr b) c       = refl
  booked-at {suc n} (inr a) (inl _) c       = refl
  booked-at {suc n} (inr a) (inr b) (c , _) = booked-at a b c

paid-more : (a : Var n) (c : Family Nat n) (g : Region n) → paid-for (book a c) g ≡ times a g + paid-for c g
paid-more a c []      = refl
paid-more a c (b ∷ g) = trans (cong (_+ paid-for (book a c) g) (booked-at a b c)) (trans (cong ((one-if (same a b) + at c b) +_) (paid-more a c g)) (four (one-if (same a b)) (at c b) (times a g) (paid-for c g)))
  where
  four : (w x y z : Nat) → (w + x) + (y + z) ≡ (w + y) + (x + z)
  four w x y z = trans (+-assoc w x (y + z)) (trans (cong (w +_) (swapped x y z)) (sym (+-assoc w y (x + z))))

one-more : (a : Var n) (c : Family Nat n) → all-paid (book a c) ≡ suc (all-paid c)
one-more {n} a c = trans (paid-more a c (names (everyone n))) (cong (_+ all-paid c) (once-each n a))

none-yet : (n : Nat) → all-paid (booked (opening-turns {n})) ≡ 0
none-yet n = zeros (names (everyone n)) λ a → at-zero n a
  where
  at-zero : (n : Nat) (a : Var n) → at (booked (opening-turns {n})) a ≡ 0
  at-zero (suc n) (inl _) = refl
  at-zero (suc n) (inr a) = at-zero n a
  zeros : (g : Region n) → ((a : Var n) → at (booked (opening-turns {n})) a ≡ 0) → paid-for (booked (opening-turns {n})) g ≡ 0
  zeros []      h = refl
  zeros (a ∷ g) h = trans (cong (_+ paid-for (booked (opening-turns {n})) g) (h a)) (zeros g h)

------------------------------------------------------------------------
-- 4. Whose turn it is

private
  infix 4 _⊑_
  _⊑_ : Nat → Nat → Set
  a ⊑ b = (a ≤ᵇ b) ≡ true

  ⊑-refl : (a : Nat) → a ⊑ a
  ⊑-refl zero    = refl
  ⊑-refl (suc a) = ⊑-refl a

  ⊑-trans : (a b c : Nat) → a ⊑ b → b ⊑ c → a ⊑ c
  ⊑-trans zero    b       c       _ _ = refl
  ⊑-trans (suc a) (suc b) (suc c) p q = ⊑-trans a b c p q
  ⊑-trans (suc a) zero    c       ()
  ⊑-trans (suc a) (suc b) zero    _ ()

  ⊑-other : (a b : Nat) → (a ≤ᵇ b) ≡ false → b ⊑ a
  ⊑-other zero    b       ()
  ⊑-other (suc a) zero    _ = refl
  ⊑-other (suc a) (suc b) e = ⊑-other a b e

  ⊑-more : (k a : Nat) → a ⊑ k + a
  ⊑-more zero    a = ⊑-refl a
  ⊑-more (suc k) a = ⊑-trans a (k + a) (suc (k + a)) (⊑-more k a) (next (k + a))
    where
    next : (b : Nat) → b ⊑ suc b
    next zero    = refl
    next (suc b) = next b

  each-of : {P : A → Set} (as : List A) → Each P as → {a : A} → a ∈ as → P a
  each-of {P = P} (a ∷ as) (p , ps) (inl e) = subst P e p
  each-of         (a ∷ as) (p , ps) (inr i) = each-of as ps i

  to-each : {P : A → Set} (as : List A) → ((a : A) → a ∈ as → P a) → Each P as
  to-each []       _ = tt
  to-each (a ∷ as) h = h a (inl refl) , to-each as λ b i → h b (inr i)

module _ (f : A → Nat) where
  private
    Sorted : List A → Set
    Sorted []       = ⊤
    Sorted (a ∷ as) = Each (λ b → f a ⊑ f b) as × Sorted as

    put-sorted : (a : A) (bs : List A) → Sorted bs → Sorted (put f a bs)
    put-sorted a []       _        = tt , tt
    put-sorted a (b ∷ bs) (l , S) = by (f a ≤ᵇ f b) refl
      where
      by : (c : Bool) → (f a ≤ᵇ f b) ≡ c → Sorted (choose c (a ∷ b ∷ bs) (b ∷ put f a bs))
      by true  e = (e , to-each bs λ d i → ⊑-trans (f a) (f b) (f d) e (each-of bs l i)) , l , S
      by false e = each-put f a bs (⊑-other (f a) (f b) e) l , put-sorted a bs S

    order-sorted : (as : List A) → Sorted (in-order f as)
    order-sorted []       = tt
    order-sorted (a ∷ as) = put-sorted a (in-order f as) (order-sorted as)

    from-there : (before : List A) (g : A) (later : List A) → Sorted (before ++ g ∷ later) → Each (λ b → f g ⊑ f b) later
    from-there []           g later (l , _) = l
    from-there (_ ∷ before) g later (_ , S) = from-there before g later S

    in-three : {P : A → Set} (before : List A) (g : A) (later : List A) → Each P before → P g → Each P later → Each P (before ++ g ∷ later)
    in-three []           g later _        p q = p , q
    in-three (_ ∷ before) g later (b , bs) p q = b , in-three before g later bs p q

  -- If all before g have this property, all of the list have it or are no less than g.
  no-less : {D : A → Set} (as before : List A) (g : A) (later : List A) → in-order f as ≡ before ++ g ∷ later → Each D before → Each (λ b → D b ⊎ (f g ⊑ f b)) as
  no-less {D} as before g later e ds = each-as-before f as (subst (Each _) (sym e)
    (in-three before g later (to-each before λ b i → inl (each-of before ds i)) (inr (⊑-refl (f g)))
      (to-each later λ b i → inr (each-of later (from-there before g later (subst Sorted e (order-sorted as))) i))))

  is-there : (as before : List A) (g : A) (later : List A) → in-order f as ≡ before ++ g ∷ later → g ∈ as
  is-there as before g later e = at-place before later (subst (Each (_∈ as)) e (each-in-order f as (to-each as λ _ i → i)))
    where
    at-place : (before later : List A) → Each (_∈ as) (before ++ g ∷ later) → g ∈ as
    at-place []           later (p , _)  = p
    at-place (_ ∷ before) later (_ , ps) = at-place before later ps

private
  suc-out : (a b : Nat) → a + suc b ≡ suc (a + b)
  suc-out zero    b = refl
  suc-out (suc a) b = cong suc (suc-out a b)

  in-there : (a : Var n) (g : Region n) → a ∈ g → Σ Nat λ k → times a g ≡ suc k
  in-there a (b ∷ g) (inl e) = times a g , cong (λ c → one-if c + times a g) (trans (cong (same a) e) (same-self a))
  in-there a (b ∷ g) (inr i) = let k , e = in-there a g i in one-if (same a b) + k , trans (cong (one-if (same a b) +_) e) (suc-out (one-if (same a b)) k)

  in-list : (g : Region n) (i : Var (size g)) → at (as-family g) i ∈ g
  in-list (a ∷ g) (inl _) = inl refl
  in-list (a ∷ g) (inr i) = inr (in-list g i)

module _ (which : {m : Nat} → Choice m) (policy : Policy) (ns : Family Nat n) (t : Known n) where

  -- This region asks: the payment is booked to a member of it. All others are done or have no lower rank.
  record Served (s : Turns n) (q : Asked n) (s′ : Turns n) : Set where
    constructor served
    field
      who      : Region n
      there    : who ∈ regions (ledger t)
      pays     : payer q ∈ who
      is-booked : booked s′ ≡ book (payer q) (booked s)
      others   : Each (λ h → Region-done which policy ns t h ⊎ (rank policy (booked s) who ⊑ rank policy (booked s) h)) (regions (ledger t))
  open Served public

  private
    payer-back : (g : Region n) (q : Asked (size g)) → payer (back-asked (as-family g) q) ≡ at (as-family g) (payer q)
    payer-back g (plain (pair _ _))     = refl
    payer-back g (plain (triple _ _ _)) = refl
    payer-back g (wanted _ _ _ _ _)     = refl

    module _ (s : Turns n) where
      Is-right : Look (worth ns) (Turns n) (All-done which policy ns) t → Set
      Is-right (told _)       = ⊤
      Is-right (probe q _ s′) = Served s q s′

      -- One region has all members.
      whole-right : ({a : Var n} → Σ (Region n) λ g → (g ∈ regions (ledger t)) × ((a ∈ g) × ((h : Region n) → h ∈ regions (ledger t) → g ≡ h))) →
                    (w : Look (worth ns) (Place n) (Told ns) t) → Is-right (from-whole which policy ns t s w)
      whole-right only (told _)      = tt
      whole-right only (probe q o p) = let g , i , j , e = only {payer q} in
        served g i j refl (to-each (regions (ledger t)) λ h k → inr (subst (λ h → rank policy (booked s) g ⊑ rank policy (booked s) h) (e h k) (⊑-refl (rank policy (booked s) g))))

      turn-right : (k l : Region n) (ks : List (Region n)) (e : regions (ledger t) ≡ k ∷ l ∷ ks) (w : Turn which policy ns t (ranked which policy ns t s (k ∷ l ∷ ks))) → Is-right (from-turn which policy ns t s k l ks e w)
      turn-right k l ks e (none _)                         = tt
      turn-right k l ks e (turn before g later f ds q o p) = served g (subst (g ∈_) (sym e) (is-there (rank policy (booked s)) (k ∷ l ∷ ks) before g later f))
        (subst (_∈ g) (sym (payer-back g q)) (in-list g (payer q))) (cong (λ a → book a (booked s)) (sym (payer-back g q)))
        (subst (Each _) (sym e) (no-less (rank policy (booked s)) (k ∷ l ∷ ks) before g later f ds))

      among-right : (gs : List (Region n)) (e : regions (ledger t) ≡ gs) → Is-right (ask-among which policy ns t s gs e)
      among-right []             e = whole-right (λ {a} → let g , i , j = its-region (ledger t) a in ⊥-elim (nowhere {g} (subst (g ∈_) e i))) (look-for ns t (whole s))
        where
        nowhere : {g : Region n} → g ∈ [] → ⊥
        nowhere ()
      among-right (k ∷ [])       e = whole-right (λ {a} → let g , i , j = its-region (ledger t) a in g , i , j , λ h l → trans (sym (it g (subst (g ∈_) e i))) (it h (subst (h ∈_) e l))) (look-for ns t (whole s))
        where
        it : (g : Region n) → g ∈ (k ∷ []) → k ≡ g
        it g (inl f) = f
        it g (inr ())
      among-right gs@(k ∷ l ∷ ks) e = turn-right k l ks e (next-turn which policy ns t (places s) (ranked which policy ns t s gs)
        (each-in-order (rank policy (booked s)) gs (subst (Each Single) e (singles which policy ns t))))

  whose-turn : (s : Turns n) (q : Asked n) (o : worth ns t q ≡ true) (s′ : Turns n) → ask-by-region which policy ns t s ≡ probe q o s′ → Served s q s′
  whose-turn s q o s′ e = subst (Is-right s) e (among-right s (regions (ledger t)) refl)

  -- The region that asks has paid one more, and all others what they had paid.
  module _ {s s′ : Turns n} {q : Asked n} (S : Served s q s′) where

    the-payer : paid-for (booked s′) (who S) ≡ suc (paid-for (booked s) (who S))
    the-payer = trans (cong (λ c → paid-for c (who S)) (is-booked S)) (trans (paid-more (payer q) (booked s) (who S)) (cong (_+ paid-for (booked s) (who S)) (once (in-there (payer q) (who S) (pays S)) (each-of (regions (ledger t)) (singles which policy ns t) (there S) (payer q)))))
      where
      once : {k : Nat} → Σ Nat (λ l → k ≡ suc l) → (k ≡ 0) ⊎ (k ≡ 1) → k ≡ 1
      once (_ , e) (inl z) = ⊥-elim (never (trans (sym e) z))
        where
        never : {l : Nat} → suc l ≡ 0 → ⊥
        never ()
      once _       (inr e) = e

    no-less-paid : (h : Region n) → paid-for (booked s) h ⊑ paid-for (booked s′) h
    no-less-paid h = subst (paid-for (booked s) h ⊑_) (sym (trans (cong (λ c → paid-for c h) (is-booked S)) (paid-more (payer q) (booked s) h))) (⊑-more (times (payer q) h) (paid-for (booked s) h))

-- In a rotation no region gets more than one probe ahead of one that isn't done.
one-ahead : (which : {m : Nat} → Choice m) (ns : Family Nat n) (t : Known n) {s s′ : Turns n} {q : Asked n} (S : Served which in-rotation ns t s q s′) →
            Each (λ h → Region-done which in-rotation ns t h ⊎ (paid-for (booked s′) (who S) ⊑ suc (paid-for (booked s′) h))) (regions (ledger t))
one-ahead which ns t {s} {s′} S = each-map (λ h → λ { (inl d) → inl d ; (inr l) → inr (subst (_⊑ suc (paid-for (booked s′) h)) (sym (the-payer which in-rotation ns t S))
  (⊑-trans (paid-for (booked s) (who S)) (paid-for (booked s) h) (paid-for (booked s′) h) l (no-less-paid which in-rotation ns t S h))) }) (regions (ledger t)) (others S)

------------------------------------------------------------------------
-- 5. What each probe keeps, the client keeps: for any certificate.

module _ {L Q R P : Set} {V : L → Set} (ask : L → Q → Bool) (bounds : L → Limits) (questions : R → L → List Q) (last : L → List Q) (period : Maybe Nat) (solve pay : L → Q → L)
         (look-for : (t : L) → P → Look ask P V t) where
  open Probing ask bounds questions last period solve pay look-for

  module Place-kept (Good : P → Nat → Set) (one-probe : (t : L) (p : P) (k : Nat) (q : Q) (o : ask t q ≡ true) (p′ : P) → look-for t p ≡ probe q o p′ → Good p k → Good p′ (suc k)) where

    mutual

      spend-keeps-place : (a : Nat) (s : State) → Good (place s) (probed s) → Good (place (fst (spend a s))) (probed (fst (spend a s)))
      spend-keeps-place zero    s                                               h = h
      spend-keeps-place (suc a) (state (waiting t k d q qs rs u _) p b l ps) h = spend-keeps-place a (state (onward rs qs (solve t q) k d u) p b l (q ∷ ps)) h
      spend-keeps-place (suc a) (state (done t k) p b l ps)                   h = probes-keep-place a t k p b l ps (meets k) h

      probes-keep-place : (a : Nat) (t : L) (k : Limits) (p : P) (b l : Nat) (ps : List Q) (e : Bool) → Good p l → Good (place (fst (probes a t k p b l ps e))) (probed (fst (probes a t k p b l ps e)))
      probes-keep-place a t k p b       l ps true  h = h
      probes-keep-place a t k p zero    l ps false h = h
      probes-keep-place a t k p (suc b) l ps false h = by (look-for t p) refl
        where
        by : (w : Look ask P V t) → look-for t p ≡ w → Good (place (fst (probed-with a t k p b l ps w))) (probed (fst (probed-with a t k p b l ps w)))
        by (told _)       _ = h
        by (probe q o p′) e = spend-keeps-place a (state (with-ledger (pay t q) (done t k)) p′ b (suc l) (q ∷ ps)) (one-probe t p l q o p′ e h)
