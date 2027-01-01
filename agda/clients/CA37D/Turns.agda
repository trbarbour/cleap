{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37D, what computes: a certificate for CA35S's client that asks region by region. CA35S's own one stops as soon as four members are named that
-- share too much. Here only their region stops, and the others go on.
--
--   1. The regions are read from the ledger before each probe. So after a split each part is a region of its own, whoever paid for the empty pair.
--   2. A region is done if its limits meet, or if CA35D's verdict names four of its members. Otherwise CA35S's certificate for the region's own ledger names
--      a question, and the whole client pays it.
--   3. A policy gives each region a rank, from the number of its members and from what was paid for it. The least rank goes first.
--   4. Each payment is booked to one member of the question. A region has paid what its members have. So on a split each part takes its members'
--      payments with it, and none is lost or counted twice.
--
-- As long as there is only one region, it is CA35S's certificate for the whole ledger.

module CA37D.Turns where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose)
open import CA13H.Language using (Var)
open import CA15C.Finite using (size)
open import CA29D.Forest using (Family ; at)
open import CA30E.Grow using (each ; same)
open import CA30R.Ledger using (Ledger ; change)
open import CA31E.Resume using (meets)
open import CA32D.Many using (Choice)
open import CA32R.Combined using (many-bounds)
open import CA33F.Tail using (Known ; ledger ; Asked ; worth)
open import CA34K.Once using (Each)
open import CA35D.Triples using (Four ; verdict ; closed-by ; number-is ; uncovered)
open import CA35S.Probes using (Look ; told ; probe)
open import CA35S.Triples using (Place ; start ; look-for ; Told ; counted ; open-four)
open import CA36D.Regions using (regions ; as-family ; limits-at)
open import CA36D.Split using (times ; in-all ; exactly-once)
open import CA37D.Own using (Single ; distinct ; part-of ; back-asked ; payer ; worth-same)

private variable
  A : Set
  m n : Nat

Region : Nat → Set
Region n = List (Var n)

------------------------------------------------------------------------
-- 1. What was paid for whom

paid-for : Family Nat n → Region n → Nat
paid-for c []       = 0
paid-for c (a ∷ g) = at c a + paid-for c g

book : Var n → Family Nat n → Family Nat n
book a c = change suc c a

-- A rank from the number of members and what was paid for them
Policy : Set
Policy = (members paid : Nat) → Nat

in-rotation smallest-first : Policy
in-rotation    _ p = p
smallest-first m _ = m

rank : Policy → Family Nat n → Region n → Nat
rank policy c g = policy (size g) (paid-for c g)

-- The least rank first. Of equal ones the earlier one stays first.
module _ (f : A → Nat) where

  put : A → List A → List A
  put a []       = a ∷ []
  put a (b ∷ bs) = choose (f a ≤ᵇ f b) (a ∷ b ∷ bs) (b ∷ put a bs)

  in-order : List A → List A
  in-order []       = []
  in-order (a ∷ as) = put a (in-order as)

  module _ {P : A → Set} where

    each-put : (a : A) (bs : List A) → P a → Each P bs → Each P (put a bs)
    each-put a []       p _        = p , tt
    each-put a (b ∷ bs) p (q , qs) = by (f a ≤ᵇ f b)
      where
      by : (c : Bool) → Each P (choose c (a ∷ b ∷ bs) (b ∷ put a bs))
      by true  = p , q , qs
      by false = q , each-put a bs p qs

    each-in-order : (as : List A) → Each P as → Each P (in-order as)
    each-in-order []       _        = tt
    each-in-order (a ∷ as) (p , ps) = each-put a (in-order as) p (each-in-order as ps)

    each-unput : (a : A) (bs : List A) → Each P (put a bs) → P a × Each P bs
    each-unput a []       (p , _) = p , tt
    each-unput a (b ∷ bs)         = by (f a ≤ᵇ f b)
      where
      by : (c : Bool) → Each P (choose c (a ∷ b ∷ bs) (b ∷ put a bs)) → P a × Each P (b ∷ bs)
      by true  ps       = ps
      by false (q , qs) = let p , ps = each-unput a bs qs in p , q , ps

    each-as-before : (as : List A) → Each P (in-order as) → Each P as
    each-as-before []       _  = tt
    each-as-before (a ∷ as) ps = let q , qs = each-unput a (in-order as) ps in q , each-as-before as qs

------------------------------------------------------------------------
-- 2. The places in the regions' lists of questions

data Held (n : Nat) : Set where
  held : (g : Region n) → Place (size g) → Held n

-- Is it the very same list?
the-same : (h g : Region n) → Maybe (size h ≡ size g)
the-same []      []       = just refl
the-same []      (_ ∷ _)  = nothing
the-same (_ ∷ _) []       = nothing
the-same (a ∷ h) (b ∷ g)  = choose (same a b) (one-more (the-same h g)) nothing
  where
  one-more : Maybe (size h ≡ size g) → Maybe (suc (size h) ≡ suc (size g))
  one-more nothing  = nothing
  one-more (just e) = just (cong suc e)

-- A region that isn't as it was starts anew.
place-of : (g : Region n) → List (Held n) → Place (size g)
place-of g []              = start
place-of g (held h p ∷ hs) = by (the-same h g)
  where
  by : Maybe (size h ≡ size g) → Place (size g)
  by nothing  = place-of g hs
  by (just e) = subst Place e p

is-one-of : Var n → Region n → Bool
is-one-of a []       = false
is-one-of a (b ∷ g) = choose (same a b) true (is-one-of a g)

meeting : Region n → Region n → Bool
meeting []       g = false
meeting (a ∷ h) g = choose (is-one-of a g) true (meeting h g)

-- Two regions have no member in common. So what has one with this region is this region before, or before a split.
remember : (g : Region n) → Place (size g) → List (Held n) → List (Held n)
remember g p hs = held g p ∷ others hs
  where
  others : List (Held _) → List (Held _)
  others []                = []
  others (held h q ∷ hs) = choose (meeting h g) (others hs) (held h q ∷ others hs)

-- Where the certificate stands: in the whole, what was paid for each member, and in the regions
record Turns (n : Nat) : Set where
  constructor turns
  field
    whole  : Place n
    booked : Family Nat n
    places : List (Held n)
open Turns public

opening-turns : Turns n
opening-turns = turns start (nothing-booked _) []
  where
  nothing-booked : (n : Nat) → Family Nat n
  nothing-booked zero    = tt
  nothing-booked (suc n) = nothing-booked n , 0

------------------------------------------------------------------------
-- 3. One ledger: it is done, or it names a question

data Done (which : Choice m) (ns : Family Nat m) (t : Known m) : Set where
  closed  : meets (limits-at which ns (ledger t)) ≡ true → Done which ns t
  blocked : (f : Four m) (fs : List (Four m)) → verdict ns (ledger t) ≡ uncovered f fs → Done which ns t

data Asks (which : Choice m) (ns : Family Nat m) (t : Known m) : Set where
  done : Done which ns t → Asks which ns t
  asks : (q : Asked m) → worth ns t q ≡ true → Place m → Asks which ns t

private
  reflected : (u : Nat) → (u ≤ᵇ u) ≡ true
  reflected zero    = refl
  reflected (suc u) = reflected u

module _ (which : Choice m) (ns : Family Nat m) (t : Known m) where

  -- With a number the limits meet.
  number-closes : (u : Nat) → verdict ns (ledger t) ≡ number-is u → meets (limits-at which ns (ledger t)) ≡ true
  number-closes u e = by (meets k) refl
    where
    k = many-bounds which ns (ledger t)
    by : (b : Bool) → meets k ≡ b → meets (choose b k (closed-by (verdict ns (ledger t)) k)) ≡ true
    by true  h = h
    by false _ = trans (cong (λ v → meets (closed-by v k)) e) (reflected u)

  asks-next : Place m → Asks which ns t
  asks-next p = by (meets (limits-at which ns (ledger t))) refl
    where
    from : Look (worth ns) (Place m) (Told ns) t → Asks which ns t
    from (told (counted u e))      = done (closed (number-closes u e))
    from (told (open-four f fs e)) = done (blocked f fs e)
    from (probe q o p′)            = asks q o p′
    by : (b : Bool) → meets (limits-at which ns (ledger t)) ≡ b → Asks which ns t
    by true  e = done (closed e)
    by false _ = from (look-for ns t p)

------------------------------------------------------------------------
-- 4. All regions

module _ (which : {m : Nat} → Choice m) (policy : Policy) (ns : Family Nat n) where

  module _ (t : Known n) where

    -- The region's own ledger says it.
    Region-done : Region n → Set
    Region-done g = Done which (each (at ns) (as-family g)) (part-of t (as-family g))

    -- Whose turn it is. All before it are done.
    data Turn (gs : List (Region n)) : Set where
      none : Each Region-done gs → Turn gs
      turn : (before : List (Region n)) (g : Region n) (later : List (Region n)) → gs ≡ before ++ g ∷ later → Each Region-done before →
             (q : Asked (size g)) → worth ns t (back-asked (as-family g) q) ≡ true → Place (size g) → Turn gs

    next-turn : List (Held n) → (gs : List (Region n)) → Each Single gs → Turn gs
    next-turn hs []       _       = none tt
    next-turn hs (g ∷ gs) (s , S) = by (asks-next which (each (at ns) (as-family g)) (part-of t (as-family g)) (place-of g hs))
      where
      after : Region-done g → Turn gs → Turn (g ∷ gs)
      after d (none ds)                       = none (d , ds)
      after d (turn before h later e ds q o p) = turn (g ∷ before) h later (cong (g ∷_) e) (d , ds) q o p
      by : Asks which (each (at ns) (as-family g)) (part-of t (as-family g)) → Turn (g ∷ gs)
      by (done d)     = after d (next-turn hs gs S)
      by (asks q o p) = turn [] g gs refl tt q (trans (turned q) o) p
        where
        turned : (q : Asked (size g)) → worth ns t (back-asked (as-family g) q) ≡ worth (each (at ns) (as-family g)) (part-of t (as-family g)) q
        turned q = sym (worth-same ns t (as-family g) (distinct g s) q)

    each-single : (gs : List (Region n)) → ((a : Var n) → (in-all a gs ≡ 0) ⊎ (in-all a gs ≡ 1)) → Each Single gs
    each-single []       _ = tt
    each-single (g ∷ gs) h = (λ a → first (times a g) (h a)) , each-single gs λ a → rest (times a g) (h a)
      where
      first : (k : Nat) {l : Nat} → (k + l ≡ 0) ⊎ (k + l ≡ 1) → (k ≡ 0) ⊎ (k ≡ 1)
      first zero          _        = inl refl
      first (suc zero)    _        = inr refl
      first (suc (suc k)) (inl ())
      first (suc (suc k)) (inr ())
      less-one : Nat → Nat
      less-one zero    = zero
      less-one (suc k) = k
      rest : (k : Nat) {l : Nat} → (k + l ≡ 0) ⊎ (k + l ≡ 1) → (l ≡ 0) ⊎ (l ≡ 1)
      rest zero          h        = h
      rest (suc zero)    (inl ())
      rest (suc zero)    (inr e)  = inl (cong less-one e)
      rest (suc (suc k)) (inl ())
      rest (suc (suc k)) (inr ())

    singles : Each Single (regions (ledger t))
    singles = each-single (regions (ledger t)) λ a → inr (exactly-once (ledger t) a)

    -- What the certificate can tell in the end
    data All-done : Set where
      in-one     : Told ns t → All-done        -- with one region, or no member
      in-regions : (g h : Region n) (gs : List (Region n)) → regions (ledger t) ≡ g ∷ h ∷ gs → Each Region-done (regions (ledger t)) → All-done

  module _ (t : Known n) (s : Turns n) where

    -- One region: CA35S's certificate for the whole ledger
    from-whole : Look (worth ns) (Place n) (Told ns) t → Look (worth ns) (Turns n) All-done t
    from-whole (told v)      = told (in-one v)
    from-whole (probe q o p) = probe q o (turns p (book (payer q) (booked s)) (places s))

    ranked : List (Region n) → List (Region n)
    ranked = in-order (rank policy (booked s))

    from-turn : (g h : Region n) (gs : List (Region n)) → regions (ledger t) ≡ g ∷ h ∷ gs → Turn t (ranked (g ∷ h ∷ gs)) → Look (worth ns) (Turns n) All-done t
    from-turn g h gs e (none ds)              = told (in-regions g h gs e (subst (Each (Region-done t)) (sym e) (each-as-before (rank policy (booked s)) (g ∷ h ∷ gs) ds)))
    from-turn _ _ _  _ (turn _ g _ _ _ q o p) = probe (back-asked (as-family g) q) o (turns (whole s) (book (at (as-family g) (payer q)) (booked s)) (remember g p (places s)))

    ask-among : (gs : List (Region n)) → regions (ledger t) ≡ gs → Look (worth ns) (Turns n) All-done t
    ask-among []             e = from-whole (look-for ns t (whole s))
    ask-among (_ ∷ [])       e = from-whole (look-for ns t (whole s))
    ask-among gs@(g ∷ h ∷ others) e = from-turn g h others e (next-turn t (places s) (ranked gs) (each-in-order (rank policy (booked s)) gs (subst (Each Single) e (singles t))))

  ask-by-region : (t : Known n) → Turns n → Look (worth ns) (Turns n) All-done t
  ask-by-region t s = ask-among t s (regions (ledger t)) refl
