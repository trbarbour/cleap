{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38G, no choice of blocks is paid for twice, for any members and any solve.
--
-- `Future W p` says which choices p the work W may still pay for. In an open union with first member a these are: a with one of those that it still has to
-- be solved with; a with two or more of the others, from the inner union; and two or more of the others without a. A step pays for a choice that was in
-- the future and isn't any more (`stepped`). The three kinds differ in the own block of a member:
--   a with m        has m's own block, which no other pair of a has, and a choice with two others has one that isn't in it.
--   without a       a's own block isn't in it.
-- So in the log of any budget two entries always differ in a block (`log-unlike`).
module CA38G.Unique where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose)
open import CA37G.Walk
open import CA38G.Labelled
open import CA38G.Labels

-- All that are in p are in q.
_⊑_ : Choice → Choice → Set
p ⊑ q = (i : Nat) → at i p ≡ true → at i q ≡ true

_union-of_and_ : Choice → Choice → Choice → Set
r union-of p and q = (i : Nat) → at i r ≡ (at i p || at i q)

private
  or-left : {a b c : Bool} → c ≡ (a || b) → a ≡ true → c ≡ true
  or-left e refl = e

  or-right : {a b c : Bool} → c ≡ (a || b) → b ≡ true → c ≡ true
  or-right {true}  e refl = e
  or-right {false} e refl = e

  or-none : {a b c : Bool} → c ≡ (a || b) → a ≡ false → b ≡ false → c ≡ false
  or-none e refl refl = e

  ⊑-trans : {p q r : Choice} → p ⊑ q → q ⊑ r → p ⊑ r
  ⊑-trans f g i e = g i (f i e)

  apart-from : (p q : Choice) (i : Nat) → at i p ≡ true → at i q ≡ false → Differ p q
  apart-from p q i a b = i , inl (a , b)

module Once-each {X : Set} (meet : X → X → Maybe (X × Nat)) where
  open Tagged meet
  open T

  own-of : Member → Nat
  own-of m = own (tag-of m)

  set-of : Member → Choice
  set-of m = made (tag-of m)

  Other : Member → Member → Set
  Other x y = own-of x ≡ own-of y → ⊥

  -- Each has its own block, and no other one of them has it.
  record Clean (ms : List Member) : Set where
    field
      has-own : (x : Member) → x ∈ ms → at (own-of x) (set-of x) ≡ true
      alone   : (x y : Member) → x ∈ ms → y ∈ ms → Other x y → at (own-of x) (set-of y) ≡ false
  open Clean public

  Unlike : List Member → Set
  Unlike []       = ⊤
  Unlike (m ∷ ms) = ((x : Member) → x ∈ ms → Other m x) × Unlike ms

  Part : List Member → List Member → Set
  Part ms ns = (x : Member) → x ∈ ms → x ∈ ns

  clean-part : {ms ns : List Member} → Part ms ns → Clean ns → Clean ms
  clean-part p c = record { has-own = λ x m → has-own c x (p x m) ; alone = λ x y m n → alone c x y (p x m) (p y n) }

  ------------------------------------------------------------------------
  -- 1. Choices that may still come

  record Two (ms : List Member) (p : Choice) : Set where
    field
      one two : Member
      one-in  : one ∈ ms
      two-in  : two ∈ ms
      other   : Other one two
      has-one : set-of one ⊑ p
      has-two : set-of two ⊑ p
  open Two public

  -- Nothing is in it that no member has.
  Within : List Member → Choice → Set
  Within ms p = (i : Nat) → ((x : Member) → x ∈ ms → at i (set-of x) ≡ false) → at i p ≡ false

  Chosen : List Member → Choice → Set
  Chosen ms p = Two ms p × Within ms p

  record Inner (a : Member) (rest : List Member) (p : Choice) : Set where
    field
      has-first : set-of a ⊑ p
      two-more  : Two rest p
      no-others : Within (a ∷ rest) p
  open Inner public

  Pair : Member → List Member → Choice → Set
  Pair a ms p = Σ Member λ x → (x ∈ ms) × (p union-of set-of a and set-of x)

  Future : Open → Choice → Set
  Future (meeting s a m ms d rest) p = Pair a (m ∷ ms) p ⊎ (Inner a rest p ⊎ Chosen rest p)
  Future (within s a W rest)       p = Future W p ⊎ Chosen rest p

  Later : Work → Choice → Set
  Later (done s)  p = ⊥
  Later (still W) p = Future W p

  ------------------------------------------------------------------------
  -- 2. What holds of the members of the work

  -- z was made from a and one of the others, and is known by that one's own block.
  Made : Member → List Member → Member → Set
  Made a rest z = Σ Member λ x → (x ∈ rest) × ((own-of z ≡ own-of x) × (set-of z union-of set-of a and set-of x))

  record Good (ms : List Member) : Set where
    field
      clean  : Clean ms
      unlike : Unlike ms
  open Good public

  record Fits-meeting (a : Member) (todo d rest : List Member) : Set where
    field
      good    : Good (a ∷ rest)
      part    : Part todo rest
      todo-un : Unlike todo
      made-of : (z : Member) → z ∈ d → Made a rest z
      d-un    : Unlike d
      across  : (z x : Member) → z ∈ d → x ∈ todo → Other z x
  open Fits-meeting public

  Fits : Open → Set
  Fits (meeting s a m ms d rest) = Fits-meeting a (m ∷ ms) d rest
  Fits (within s a W rest)       = Good (a ∷ rest) × (((p : Choice) → Future W p → Inner a rest p) × Fits W)

  Fits-work : Work → Set
  Fits-work (done s)  = ⊤
  Fits-work (still W) = Fits W

  private
    good-rest : {a : Member} {rest : List Member} → Good (a ∷ rest) → Good rest
    good-rest g = record { clean = clean-part (λ x → inr) (clean g) ; unlike = snd (unlike g) }

    more-two : {ms ns : List Member} {p : Choice} → Part ms ns → Two ms p → Two ns p
    more-two f t = record { one = one t ; two = two t ; one-in = f (one t) (one-in t) ; two-in = f (two t) (two-in t) ; other = other t ; has-one = has-one t ; has-two = has-two t }

    more-within : {ms ns : List Member} {p : Choice} → Part ms ns → Within ms p → Within ns p
    more-within f w i n = w i λ x m → n x (f x m)

    inner-chosen : {a : Member} {rest : List Member} {p : Choice} → Inner a rest p → Chosen (a ∷ rest) p
    inner-chosen i = more-two (λ x → inr) (two-more i) , no-others i

    rest-chosen : {a : Member} {rest : List Member} {p : Choice} → Chosen rest p → Chosen (a ∷ rest) p
    rest-chosen {p = p} (t , w) = more-two (λ x → inr) t , more-within {p = p} (λ x → inr) w

  -- A new union pays only for choices of two or more of its members.
  next-fits : (s : Nat) (ms : List Member) → Good ms → Fits-work (next s ms) × ((p : Choice) → Later (next s ms) p → Chosen ms p)
  next-fits s []           g = tt , λ p ()
  next-fits s (a ∷ [])     g = tt , λ p ()
  next-fits s (a ∷ m ∷ ms) g = record { good = g ; part = λ x i → i ; todo-un = snd (unlike g) ; made-of = λ z () ; d-un = tt ; across = λ z x () }
                             , λ { p (inl (x , (i , u))) → pair x i u ; p (inr (inl i)) → inner-chosen i ; p (inr (inr c)) → rest-chosen c }
    where
    pair : {p : Choice} (x : Member) → x ∈ (m ∷ ms) → p union-of set-of a and set-of x → Chosen (a ∷ m ∷ ms) p
    pair x i u = record { one = a ; two = x ; one-in = inl refl ; two-in = inr i ; other = fst (unlike g) x i ; has-one = λ k → or-left (u k) ; has-two = λ k → or-right (u k) }
               , λ k n → or-none (u k) (n a (inl refl)) (n x (inr i))

  wrap-fits : (s : Nat) (a : Member) (V : Work) (rest : List Member) → Good (a ∷ rest) → Fits-work V → ((p : Choice) → Later V p → Inner a rest p) →
              Fits-work (wrap s a V rest) × ((p : Choice) → Later (wrap s a V rest) p → Later V p ⊎ Chosen rest p)
  wrap-fits s a (done k)  rest g f up = fst N , λ p l → inr (snd N p l)
    where N = next-fits _ rest (good-rest g)
  wrap-fits s a (still V) rest g f up = (g , (up , f)) , λ p l → l

  -- The joint members are a union of their own, and its choices have a and two or more others.
  inner-fits : (a : Member) (d rest : List Member) → Fits-meeting a [] d rest → Good d × ((p : Choice) → Chosen d p → Inner a rest p)
  inner-fits a d rest F = record { clean = record { has-own = own-in ; alone = not-in } ; unlike = d-un F } , up
    where
    g = good F
    from = made-of F
    own-in : (z : Member) → z ∈ d → at (own-of z) (set-of z) ≡ true
    own-in z m with from z m
    ... | x , (i , (e , u)) = or-right (u (own-of z)) (subst (λ k → at k (set-of x) ≡ true) (sym e) (has-own (clean g) x (inr i)))
    not-in : (z y : Member) → z ∈ d → y ∈ d → Other z y → at (own-of z) (set-of y) ≡ false
    not-in z y m n o with from z m | from y n
    ... | x , (i , (e , u)) | w , (j , (f , v)) = or-none (v (own-of z))
      (subst (λ k → at k (set-of a) ≡ false) (sym e) (alone (clean g) x a (inr i) (inl refl) λ q → fst (unlike g) x i (sym q)))
      (subst (λ k → at k (set-of w) ≡ false) (sym e) (alone (clean g) x w (inr i) (inr j) λ q → o (trans e (trans q (sym f)))))
    up : (p : Choice) → Chosen d p → Inner a rest p
    up p (t , w) with from (one t) (one-in t) | from (two t) (two-in t)
    ... | x , (i , (e , u)) | y , (j , (f , v)) = record
      { has-first = ⊑-trans {set-of a} {set-of (one t)} {p} (λ k → or-left (u k)) (has-one t)
      ; two-more  = record { one = x ; two = y ; one-in = i ; two-in = j ; other = λ q → other t (trans e (trans q (sym f)))
                           ; has-one = ⊑-trans {set-of x} {set-of (one t)} {p} (λ k → or-right (u k)) (has-one t)
                           ; has-two = ⊑-trans {set-of y} {set-of (two t)} {p} (λ k → or-right (v k)) (has-two t) }
      ; no-others = λ k n → w k λ z m → absent k n z m }
      where
      absent : (k : Nat) → ((x : Member) → x ∈ (a ∷ rest) → at k (set-of x) ≡ false) → (z : Member) → z ∈ d → at k (set-of z) ≡ false
      absent k n z m with from z m
      ... | x , (i , (_ , u)) = or-none (u k) (n a (inl refl)) (n x (inr i))

  onward-fits : (s : Nat) (a : Member) (ms d rest : List Member) → Fits-meeting a ms d rest →
                Fits-work (onward s a ms d rest) × ((p : Choice) → Later (onward s a ms d rest) p → Pair a ms p ⊎ (Inner a rest p ⊎ Chosen rest p))
  onward-fits s a []       d rest F = fst V , λ p l → by p (snd V p l)
    where
    I = inner-fits a d rest F
    N = next-fits 0 d (fst I)
    V = wrap-fits s a (next 0 d) rest (good F) (fst N) λ p l → snd I p (snd N p l)
    by : (p : Choice) → Later (next 0 d) p ⊎ Chosen rest p → Pair a [] p ⊎ (Inner a rest p ⊎ Chosen rest p)
    by p (inl l) = inr (inl (snd I p (snd N p l)))
    by p (inr c) = inr (inr c)
  onward-fits s a (m ∷ ms) d rest F = F , λ p l → l

  ------------------------------------------------------------------------
  -- 3. One step

  -- `p` is paid now, and V is what is left of W.
  record Stepped (W : Open) (p : Choice) (V : Work) : Set where
    field
      fits-on   : Fits-work V
      was-there : Future W p
      no-new    : (q : Choice) → Later V q → Future W q
      not-again : (q : Choice) → Later V q → Differ p q
  open Stepped public

  private
    joined : (a m : Member) → choice-of a m union-of set-of a and set-of m
    joined a m i = at-both i (set-of a) (set-of m)

    after : (s : Nat) (a m : Member) (ms d rest : List Member) (r : Maybe Member) → tagged-meet (fst a) (fst m) ≡ r → Fits-meeting a (m ∷ ms) d rest →
            Stepped (meeting s a m ms d rest) (choice-of a m) (left (after-meet s a ms d rest r))
    after s a m ms d rest r e F = by r e
      where
      g = good F
      p = choice-of a m
      m-in : m ∈ rest
      m-in = part F m (inl refl)
      has-a : at (own-of a) p ≡ true
      has-a = or-left (joined a m (own-of a)) (has-own (clean g) a (inl refl))
      -- The own block of another one isn't in a with m.
      not-there : (x : Member) → x ∈ rest → Other x m → at (own-of x) p ≡ false
      not-there x i o = or-none (joined a m (own-of x)) (alone (clean g) x a (inr i) (inl refl) λ q → fst (unlike g) x i (sym q)) (alone (clean g) x m (inr i) (inr m-in) o)
      without-a : (q : Choice) → Chosen rest q → Differ p q
      without-a q (_ , w) = apart-from p q (own-of a) has-a (w (own-of a) λ x i → alone (clean g) a x (inl refl) (inr i) (fst (unlike g) x i))
      with-two : (q : Choice) → Inner a rest q → Differ p q
      with-two q i with same-number? (own-of (one (two-more i))) (own-of m)
      ... | inr o = own-of x , inr (not-there x (one-in t) o , has-one t (own-of x) (has-own (clean g) x (inr (one-in t))))
        where
        t = two-more i
        x = one t
      ... | inl q′ = own-of y , inr (not-there y (two-in t) (λ r → other t (trans q′ (sym r))) , has-two t (own-of y) (has-own (clean g) y (inr (two-in t))))
        where
        t = two-more i
        y = two t
      other-pair : (q : Choice) → Pair a ms q → Differ p q
      other-pair q (x , (i , u)) = apart-from p q (own-of m) (or-right (joined a m (own-of m)) (has-own (clean g) m (inr m-in)))
        (or-none (u (own-of m)) (alone (clean g) m a (inr m-in) (inl refl) λ q → fst (unlike g) m m-in (sym q)) (alone (clean g) m x (inr m-in) (inr (part F x (inr i))) (fst (todo-un F) x i)))
      none-new : (q : Choice) → Pair a ms q ⊎ (Inner a rest q ⊎ Chosen rest q) → Future (meeting s a m ms d rest) q
      none-new q (inl (x , (i , u))) = inl (x , (inr i , u))
      none-new q (inr r)             = inr r
      never : (q : Choice) → Pair a ms q ⊎ (Inner a rest q ⊎ Chosen rest q) → Differ p q
      never q (inl x)       = other-pair q x
      never q (inr (inl i)) = with-two q i
      never q (inr (inr c)) = without-a q c
      there : Future (meeting s a m ms d rest) p
      there = inl (m , (inl refl , joined a m))
      goes-on : (d′ : List Member) → Fits-meeting a ms d′ rest → Stepped (meeting s a m ms d rest) p (onward s a ms d′ rest)
      goes-on d′ F′ = record { fits-on = fst O ; was-there = there ; no-new = λ q l → none-new q (snd O q l) ; not-again = λ q l → never q (snd O q l) }
        where O = onward-fits s a ms d′ rest F′
      by : (r : Maybe Member) → tagged-meet (fst a) (fst m) ≡ r → Stepped (meeting s a m ms d rest) p (left (after-meet s a ms d rest r))
      by nothing  e = goes-on d (record { good = g ; part = λ x i → part F x (inr i) ; todo-un = snd (todo-un F) ; made-of = made-of F ; d-un = d-un F ; across = λ z x i j → across F z x i (inr j) })
      by (just c) e = cases (snd a ≤ᵇ snd c)
        where
        own-is : own-of c ≡ own-of m
        own-is = cong own (tag-is-joined a m c e)
        c-made : Made a rest c
        c-made = m , (m-in , (own-is , λ i → trans (cong (λ t → at i (made t)) (tag-is-joined a m c e)) (joined a m i)))
        F′ : Fits-meeting a ms (c ∷ d) rest
        F′ = record { good = g ; part = λ x i → part F x (inr i) ; todo-un = snd (todo-un F)
                    ; made-of = λ { z (inl refl) → c-made ; z (inr i) → made-of F z i }
                    ; d-un = (λ z i q → across F z m i (inl refl) (trans (sym q) own-is)) , d-un F
                    ; across = λ { z x (inl refl) j q → fst (todo-un F) x j (trans (sym own-is) q) ; z x (inr i) j → across F z x i (inr j) } }
        N = next-fits s rest (good-rest g)
        cases : (b : Bool) → Stepped (meeting s a m ms d rest) p (choose b (next s rest) (onward s a ms (c ∷ d) rest))
        cases true  = record { fits-on = fst N ; was-there = there ; no-new = λ q l → inr (inr (snd N q l)) ; not-again = λ q l → without-a q (snd N q l) }
        cases false = goes-on (c ∷ d) F′

  private
    outside : (s : Nat) (a : Member) (W : Open) (rest : List Member) (p : Choice) → Good (a ∷ rest) → ((q : Choice) → Future W q → Inner a rest q) →
              (V : Work) → Stepped W p V → Stepped (within s a W rest) p (wrap s a V rest)
    outside s a W rest p g up V S = record
      { fits-on = fst O ; was-there = inl (was-there S) ; no-new = λ q l → new q (snd O q l) ; not-again = λ q l → again q (snd O q l) }
      where
      O = wrap-fits s a V rest g (fits-on S) λ q l → up q (no-new S q l)
      new : (q : Choice) → Later V q ⊎ Chosen rest q → Future (within s a W rest) q
      new q (inl l) = inl (no-new S q l)
      new q (inr c) = inr c
      again : (q : Choice) → Later V q ⊎ Chosen rest q → Differ p q
      again q (inl l)       = not-again S q l
      again q (inr (_ , w)) = apart-from p q (own-of a) (has-first (up p (was-there S)) (own-of a) (has-own (clean g) a (inl refl)))
        (w (own-of a) λ x i → alone (clean g) a x (inl refl) (inr i) (fst (unlike g) x i))

  stepped : (W : Open) → Fits W → Stepped W (fst (entry W)) (after-step W)
  stepped (meeting s a m ms d rest) F = after s a m ms d rest (tagged-meet (fst a) (fst m)) refl F
  stepped (within s a W rest) F = subst (Stepped (within s a W rest) (fst (entry W))) (sym (after-within s a W rest))
    (outside s a W rest (fst (entry W)) (fst F) (fst (snd F)) (after-step W) (stepped W (snd (snd F))))

  ------------------------------------------------------------------------
  -- 4. All that a budget pays for

  All-differ : List Entry → Set
  All-differ []       = ⊤
  All-differ (e ∷ es) = ((f : Entry) → f ∈ es → Differ (fst e) (fst f)) × All-differ es

  log-later : (g : Nat) (V : Work) → Fits-work V → (e : Entry) → e ∈ log g V → Later V (fst e)
  log-later zero    V         F e ()
  log-later (suc g) (done s)  F e ()
  log-later (suc g) (still W) F e (inl refl) = was-there (stepped W F)
  log-later (suc g) (still W) F e (inr i)    = no-new S (fst e) (log-later g (after-step W) (fits-on S) e i)
    where S = stepped W F

  log-unlike : (g : Nat) (V : Work) → Fits-work V → All-differ (log g V)
  log-unlike zero    V         F = tt
  log-unlike (suc g) (done s)  F = tt
  log-unlike (suc g) (still W) F = (λ f i → not-again S (fst f) (log-later g (after-step W) (fits-on S) f i)) , log-unlike g (after-step W) (fits-on S)
    where S = stepped W F

  -- What is left after a budget fits too. So nothing that was paid before a stop is paid after it (`log-in-parts`).
  leaves-fits : (g : Nat) (V : Work) → Fits-work V → Fits-work (leaves g V)
  leaves-fits zero    V         F = F
  leaves-fits (suc g) (done s)  F = tt
  leaves-fits (suc g) (still W) F = leaves-fits g (after-step W) (fits-on (stepped W F))

  -- Each paid choice has at least two of the members in it, and nothing else.
  log-chosen : (g s : Nat) (ms : List Member) → Good ms → (e : Entry) → e ∈ log g (next s ms) → Chosen ms (fst e)
  log-chosen g s ms G e i = snd (next-fits s ms G) (fst e) (log-later g (next s ms) (fst (next-fits s ms G)) e i)
