{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26M, how many records CA24N's product makes when they are in scope, and two shapes of a
-- first tree that settle it. In the good shape some draws come first, whatever they are, and
-- then only draws that the second tree doesn't read. There is at most one record for each way
-- through the first draws. In the bad one the second tree reads every draw, and each success makes a
-- record of its own.
module CA26M.Count where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime
open import Kics.Supplies using (_occurs-in_)
open import CA24N.Reach using (size)

private variable
  A B : Set

successes : Nat → Decisions → Tree A → Nat
successes n δ t = size (answers (search n δ t))

------------------------------------------------------------------------
-- The count. `CA24N.Reuse.Scoped` begins a record at each decision on a noted key, and makes it
-- when the first success uses it. The first number counts the records that have come to their end, the
-- second one the successes that use the record in scope.

used : Nat → Nat
used zero    = 0
used (suc _) = 1

side-by-side : Nat × Nat → Nat × Nat → Nat × Nat
side-by-side (c , a) (d , b) = c + d , a + b

closed : Bool → Nat × Nat → Nat × Nat
closed true  (c , a) = c + used a , 0
closed false x       = x

module _ (noted : ID → Bool) where

  counted  : Nat → Decisions → Tree A → Nat × Nat
  countedC : Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → Nat × Nat
  counted n ε (ret _)        = 0 , 1
  counted n ε (choice i l r) = countedC (decided i ε) n ε i l r
  counted n ε fail           = 0 , 0
  countedC (just false) n       ε i l r = counted n ε l
  countedC (just true)  n       ε i l r = counted n ε r
  countedC nothing      zero    ε i l r = 0 , 0
  countedC nothing      (suc n) ε i l r = side-by-side (closed (noted i) (counted n ((i , false) ∷ ε) l)) (closed (noted i) (counted n ((i , true) ∷ ε) r))

  records : Nat → Decisions → Tree A → Nat
  records n δ t = total (counted n δ t)
    where
    total : Nat × Nat → Nat
    total (c , a) = c + used a

------------------------------------------------------------------------
-- Numbers

≤-trans : (a b c : Nat) → a ≤ b → b ≤ c → a ≤ c
≤-trans zero    b       c       p q = tt
≤-trans (suc a) (suc b) (suc c) p q = ≤-trans a b c p q

module Numbers where
  ≤-up : (a b : Nat) → a ≤ b → a ≤ suc b
  ≤-up zero    b       p = tt
  ≤-up (suc a) (suc b) p = ≤-up a b p

  ≤-right : (b c d : Nat) → c ≤ d → c ≤ b + d
  ≤-right zero    c d q = q
  ≤-right (suc b) c d q = ≤-up c (b + d) (≤-right b c d q)

  ≤-plus : (a b c d : Nat) → a ≤ b → c ≤ d → a + c ≤ b + d
  ≤-plus zero    b       c d p q = ≤-right b c d q
  ≤-plus (suc a) (suc b) c d p q = ≤-plus a b c d p q

  +-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  +-assoc zero    b c = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)

  +-zero : (a : Nat) → a + 0 ≡ a
  +-zero zero    = refl
  +-zero (suc a) = cong suc (+-zero a)

  +-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
  +-suc zero    b = refl
  +-suc (suc a) b = cong suc (+-suc a b)

  +-comm : (a b : Nat) → a + b ≡ b + a
  +-comm a zero    = +-zero a
  +-comm a (suc b) = trans (+-suc a b) (cong suc (+-comm a b))

  crossed : (a b c d : Nat) → (a + b) + (c + d) ≡ (a + c) + (b + d)
  crossed a b c d = trans (+-assoc a b (c + d)) (trans (cong (a +_) (trans (sym (+-assoc b c d)) (trans (cong (_+ d) (+-comm b c)) (+-assoc c b d)))) (sym (+-assoc a c (b + d))))

  size-++ : (xs ys : List A) → size (xs ++ ys) ≡ size xs + size ys
  size-++ []       ys = refl
  size-++ (_ ∷ xs) ys = cong suc (size-++ xs ys)

  used-once : (a b : Nat) → used (a + b) ≤ used a + used b
  used-once zero    b = ≤-refl (used b)
  used-once (suc a) b = tt

  used-≤ : (a : Nat) → used a ≤ 1
  used-≤ zero    = tt
  used-≤ (suc a) = tt

  Total : Nat × Nat → Nat → Set
  Total (c , a) s = c + used a ≤ s

  close-total : (b : Bool) (x : Nat × Nat) {s : Nat} → Total x s → Total (closed b x) s
  close-total true  (c , a) {s} p = subst (λ k → k ≤ s) (sym (+-zero (c + used a))) p
  close-total false x       p = p

  both-totals : (x y : Nat × Nat) (s t : Nat) → Total x s → Total y t → Total (side-by-side x y) (s + t)
  both-totals (c , a) (d , b) s t p q = ≤-trans ((c + d) + used (a + b)) ((c + used a) + (d + used b)) (s + t)
    (subst (((c + d) + used (a + b)) ≤_) (crossed c d (used a) (used b)) (≤-plus (c + d) (c + d) (used (a + b)) (used a + used b) (≤-refl (c + d)) (used-once a b)))
    (≤-plus (c + used a) s (d + used b) t p q)

open Numbers

------------------------------------------------------------------------
-- The good shape. `s` is the tree of the first draws. What `t` has below an answer of `s` reads no
-- noted key. It may read any others.

Unnoted : (ID → Bool) → Tree A → Set
Unnoted noted t = (i : ID) → i occurs-in t → noted i ≡ false

data Over {A B : Set} (noted : ID → Bool) : Tree A → Tree B → Set where
  below   : {a : A} {t : Tree B} → Unnoted noted t → Over noted (ret a) t
  branch   : {i : ID} {l r : Tree A} {l′ r′ : Tree B} → Over noted l l′ → Over noted r r′ → Over noted (choice i l r) (choice i l′ r′)
  nothing-there : Over noted fail fail

module _ (noted : ID → Bool) where

  private
    -- Below, all is one record at most.
    one-at-most  : (n : Nat) (ε : Decisions) (t : Tree B) → Unnoted noted t → fst (counted noted n ε t) ≡ 0
    one-at-mostC : (d : Maybe Bool) (n : Nat) (ε : Decisions) (i : ID) (l r : Tree B) → Unnoted noted (choice i l r) → fst (countedC noted d n ε i l r) ≡ 0
    one-at-most n ε (ret _)        no = refl
    one-at-most n ε (choice i l r) no = one-at-mostC (decided i ε) n ε i l r no
    one-at-most n ε fail           no = refl
    one-at-mostC (just false) n       ε i l r no = one-at-most n ε l (λ j o → no j (inr (inl o)))
    one-at-mostC (just true)  n       ε i l r no = one-at-most n ε r (λ j o → no j (inr (inr o)))
    one-at-mostC nothing      zero    ε i l r no = refl
    one-at-mostC nothing      (suc n) ε i l r no = subst (λ b → fst (side-by-side (closed b L) (closed b R)) ≡ 0) (sym (no i (inl refl)))
      (none (one-at-most n ((i , false) ∷ ε) l (λ j o → no j (inr (inl o)))) (one-at-most n ((i , true) ∷ ε) r (λ j o → no j (inr (inr o)))))
      where
      L = counted noted n ((i , false) ∷ ε) l
      R = counted noted n ((i , true) ∷ ε) r
      none : {a b : Nat} → a ≡ 0 → b ≡ 0 → a + b ≡ 0
      none refl refl = refl

    over-total  : (n : Nat) (ε : Decisions) {s : Tree A} {t : Tree B} → Over noted s t → Total (counted noted n ε t) (successes n ε s)
    over-totalC : (d : Maybe Bool) (n : Nat) (ε : Decisions) (i : ID) {l r : Tree A} {l′ r′ : Tree B} → Over noted l l′ → Over noted r r′
                → Total (countedC noted d n ε i l′ r′) (size (answers (searchC d n ε i l r)))
    over-total n ε {t = t} (below no) = subst (λ c → c + used (snd (counted noted n ε t)) ≤ 1) (sym (one-at-most n ε t no)) (used-≤ (snd (counted noted n ε t)))
    over-total n ε (branch {i} p q)    = over-totalC (decided i ε) n ε i p q
    over-total n ε nothing-there      = tt
    over-totalC (just false) n       ε i p q = over-total n ε p
    over-totalC (just true)  n       ε i p q = over-total n ε q
    over-totalC nothing      zero    ε i p q = tt
    over-totalC nothing      (suc n) ε i {l} {r} {l′} {r′} p q = subst (Total (side-by-side (closed (noted i) L) (closed (noted i) R))) (sym (size-++ (answers (search n ((i , false) ∷ ε) l)) (answers (search n ((i , true) ∷ ε) r))))
      (both-totals (closed (noted i) L) (closed (noted i) R) (successes n ((i , false) ∷ ε) l) (successes n ((i , true) ∷ ε) r)
        (close-total (noted i) L (over-total n ((i , false) ∷ ε) p)) (close-total (noted i) R (over-total n ((i , true) ∷ ε) q)))
      where
      L = counted noted n ((i , false) ∷ ε) l′
      R = counted noted n ((i , true) ∷ ε) r′

  -- One record at most for each way through the first draws, for all fuel and decisions
  few-records : (n : Nat) (δ : Decisions) {s : Tree A} {t : Tree B} → Over noted s t → records noted n δ t ≤ successes n δ s
  few-records n δ {t = t} o = over-total n δ o

  -- So if there are more successes than such ways, some record serves twice.
  reused : (n : Nat) (δ : Decisions) {s : Tree A} {t : Tree B} → Over noted s t → suc (successes n δ s) ≤ successes n δ t → suc (records noted n δ t) ≤ successes n δ t
  reused n δ {s} {t} o p = ≤-trans (suc (records noted n δ t)) (suc (successes n δ s)) (successes n δ t) (few-records n δ o) p

------------------------------------------------------------------------
-- The fuel for it. A way through the first draws is worth its record if two successes lie below
-- it, within the fuel that is left there.

  Twice  : Nat → Decisions → {s : Tree A} {t : Tree B} → Over noted s t → Set
  TwiceC : Maybe Bool → Nat → Decisions → ID → {s s′ : Tree A} {t t′ : Tree B} → Over noted s t → Over noted s′ t′ → Set
  Twice n ε (below {t = t} no) = 2 ≤ successes n ε t
  Twice n ε (branch {i} p q)   = TwiceC (decided i ε) n ε i p q
  Twice n ε nothing-there      = ⊥
  TwiceC (just false) n       ε i p q = Twice n ε p
  TwiceC (just true)  n       ε i p q = Twice n ε q
  TwiceC nothing      zero    ε i p q = ⊥
  TwiceC nothing      (suc n) ε i p q = Twice n ((i , false) ∷ ε) p ⊎ Twice n ((i , true) ∷ ε) q

  private
    -- Never more records than successes
    each-total  : (n : Nat) (ε : Decisions) (t : Tree B) → Total (counted noted n ε t) (successes n ε t)
    each-totalC : (d : Maybe Bool) (n : Nat) (ε : Decisions) (i : ID) (l r : Tree B) → Total (countedC noted d n ε i l r) (size (answers (searchC d n ε i l r)))
    each-total n ε (ret _)        = tt
    each-total n ε (choice i l r) = each-totalC (decided i ε) n ε i l r
    each-total n ε fail           = tt
    each-totalC (just false) n       ε i l r = each-total n ε l
    each-totalC (just true)  n       ε i l r = each-total n ε r
    each-totalC nothing      zero    ε i l r = tt
    each-totalC nothing      (suc n) ε i l r = subst (Total (side-by-side (closed (noted i) L) (closed (noted i) R))) (sym (size-++ (answers (search n ((i , false) ∷ ε) l)) (answers (search n ((i , true) ∷ ε) r))))
      (both-totals (closed (noted i) L) (closed (noted i) R) (successes n ((i , false) ∷ ε) l) (successes n ((i , true) ∷ ε) r)
        (close-total (noted i) L (each-total n ((i , false) ∷ ε) l)) (close-total (noted i) R (each-total n ((i , true) ∷ ε) r)))
      where
      L = counted noted n ((i , false) ∷ ε) l
      R = counted noted n ((i , true) ∷ ε) r

    -- One less on one side is one less of both.
    less-left : (x y : Nat × Nat) (s t : Nat) → suc (fst x + used (snd x)) ≤ s → Total y t → suc (fst (side-by-side x y) + used (snd (side-by-side x y))) ≤ s + t
    less-left x y (suc s) t p q = both-totals x y s t p q

    less-right : (x y : Nat × Nat) (s t : Nat) → Total x s → suc (fst y + used (snd y)) ≤ t → suc (fst (side-by-side x y) + used (snd (side-by-side x y))) ≤ s + t
    less-right x y s (suc t) p q = subst (suc (fst (side-by-side x y) + used (snd (side-by-side x y))) ≤_) (sym (+-suc s t)) (both-totals x y s t p q)

    close-less : (b : Bool) (x : Nat × Nat) (s : Nat) → suc (fst x + used (snd x)) ≤ s → suc (fst (closed b x) + used (snd (closed b x))) ≤ s
    close-less true  (c , a) s p = subst (λ k → suc k ≤ s) (sym (+-zero (c + used a))) p
    close-less false x       s p = p

    twice-less  : (n : Nat) (ε : Decisions) {s : Tree A} {t : Tree B} (o : Over noted s t) → Twice n ε o → suc (fst (counted noted n ε t) + used (snd (counted noted n ε t))) ≤ successes n ε t
    twice-lessC : (d : Maybe Bool) (n : Nat) (ε : Decisions) (i : ID) {l r : Tree A} {l′ r′ : Tree B} (p : Over noted l l′) (q : Over noted r r′) → TwiceC d n ε i p q
                → suc (fst (countedC noted d n ε i l′ r′) + used (snd (countedC noted d n ε i l′ r′))) ≤ size (answers (searchC d n ε i l′ r′))
    twice-less n ε {t = t} (below no) w = subst (λ c → suc (c + used (snd (counted noted n ε t))) ≤ successes n ε t) (sym (one-at-most n ε t no))
      (≤-trans (suc (used (snd (counted noted n ε t)))) 2 (successes n ε t) (used-≤ (snd (counted noted n ε t))) w)
    twice-less n ε (branch {i} p q) w = twice-lessC (decided i ε) n ε i p q w
    twice-less n ε nothing-there ()
    twice-lessC (just false) n       ε i p q w = twice-less n ε p w
    twice-lessC (just true)  n       ε i p q w = twice-less n ε q w
    twice-lessC nothing      zero    ε i p q ()
    twice-lessC nothing      (suc n) ε i {l′ = l′} {r′} p q w = subst (suc (fst (side-by-side X Y) + used (snd (side-by-side X Y))) ≤_) (sym (size-++ (answers (search n ((i , false) ∷ ε) l′)) (answers (search n ((i , true) ∷ ε) r′)))) (by w)
      where
      L = counted noted n ((i , false) ∷ ε) l′
      R = counted noted n ((i , true) ∷ ε) r′
      X = closed (noted i) L
      Y = closed (noted i) R
      a = successes n ((i , false) ∷ ε) l′
      b = successes n ((i , true) ∷ ε) r′
      by : _ ⊎ _ → suc (fst (side-by-side X Y) + used (snd (side-by-side X Y))) ≤ a + b
      by (inl w) = less-left X Y a b (close-less (noted i) L a (twice-less n ((i , false) ∷ ε) p w)) (close-total (noted i) R (each-total n ((i , true) ∷ ε) r′))
      by (inr w) = less-right X Y a b (close-total (noted i) L (each-total n ((i , false) ∷ ε) l′)) (close-less (noted i) R b (twice-less n ((i , true) ∷ ε) q w))

  at-most-each : (n : Nat) (δ : Decisions) (t : Tree B) → records noted n δ t ≤ successes n δ t
  at-most-each n δ t = each-total n δ t

  -- Then there are fewer records than successes.
  two-below : (n : Nat) (δ : Decisions) {s : Tree A} {t : Tree B} (o : Over noted s t) → Twice n δ o → suc (records noted n δ t) ≤ successes n δ t
  two-below n δ o w = twice-less n δ o w

------------------------------------------------------------------------
-- The bad shape

  private
    One : Nat × Nat → Nat → Set
    One (c , a) s = (c + used a ≡ s) × (c + a ≡ s)

    one-each  : (n : Nat) (ε : Decisions) (t : Tree B) → ((i : ID) → i occurs-in t → noted i ≡ true) → One (counted noted n ε t) (successes n ε t)
    one-eachC : (d : Maybe Bool) (n : Nat) (ε : Decisions) (i : ID) (l r : Tree B) → ((j : ID) → j occurs-in choice i l r → noted j ≡ true)
              → One (countedC noted d n ε i l r) (size (answers (searchC d n ε i l r)))
    one-each n ε (ret _)        all = refl , refl
    one-each n ε (choice i l r) all = one-eachC (decided i ε) n ε i l r all
    one-each n ε fail           all = refl , refl
    one-eachC (just false) n       ε i l r all = one-each n ε l (λ j o → all j (inr (inl o)))
    one-eachC (just true)  n       ε i l r all = one-each n ε r (λ j o → all j (inr (inr o)))
    one-eachC nothing      zero    ε i l r all = refl , refl
    one-eachC nothing      (suc n) ε i l r all = subst (λ b → One (side-by-side (closed b L) (closed b R)) (size (answers P ++ answers Q))) (sym (all i (inl refl)))
      (by L R (one-each n ((i , false) ∷ ε) l (λ j o → all j (inr (inl o)))) (one-each n ((i , true) ∷ ε) r (λ j o → all j (inr (inr o)))))
      where
      L = counted noted n ((i , false) ∷ ε) l
      R = counted noted n ((i , true) ∷ ε) r
      P = search n ((i , false) ∷ ε) l
      Q = search n ((i , true) ∷ ε) r
      by : (x y : Nat × Nat) → One x (size (answers P)) → One y (size (answers Q)) → One (side-by-side (closed true x) (closed true y)) (size (answers P ++ answers Q))
      by (c , a) (d , b) (p , _) (q , _) = whole , whole
        where
        added : {a b c d : Nat} → a ≡ b → c ≡ d → a + c ≡ b + d
        added refl refl = refl
        whole : ((c + used a) + (d + used b)) + 0 ≡ size (answers P ++ answers Q)
        whole = trans (+-zero _) (trans (added p q) (sym (size-++ (answers P) (answers Q))))

  -- If every draw of the first tree is noted, each success makes a record, and none serves twice.
  no-reuse : (n : Nat) (δ : Decisions) (t : Tree B) → ((i : ID) → i occurs-in t → noted i ≡ true) → records noted n δ t ≡ successes n δ t
  no-reuse n δ t all = fst (one-each n δ t all)
