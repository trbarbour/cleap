{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36R, what is paid, for all blocks, ledgers, limits, budgets and turns, and for each way to group the fours.
--
-- * The candidates for four that CA36E's test names are all different (1).
-- * No four is paid twice, and none that has an answer (`fours-once`).
-- * No two pairs or triples that are paid have the same members (`threes-once`), nor does one have those of a question that was paid before.
-- * Neither budget is exceeded, and neither is used for the other (`within`).
-- * If something is lacking and its budget isn't zero, something is paid (`goes-on`, `goes-on₄`). So enough turns come to an end.
module CA36R.Once where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (choose)
open import CA13H.Language using (Var)
open import CA15C.Finite using (size)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each ; everyone)
open import CA30R.Ledger using (Ledger ; Limits)
open import CA30R.Spend using (Question ; triple ; module Solve)
open import CA31E.Once using (NoneLike ; AllUnlike ; has-now ; not-again)
open import CA31E.Resume using (meets ; unasked)
open import CA32E.Right using (AllHave ; all-still)
open import CA33D.Classes using (Reading ; reading ; missing ; read ; one-more-read ; all-singles)
open import CA34H.Cliques using (apart ; near ; groups ; names)
open import CA35D.Triples using (with-first)
open import CA35E.Cycle using (same-var)
open import CA36F.Batch using (Plan ; batch ; each-of ; fresh ; fresh-all)
open import CA36F.Right using (batch-right)
open import CA36R.Client

private variable
  A B : Set
  d j m n : Nat

------------------------------------------------------------------------
-- 1. Lists without repetition, and that of the candidates

Distinct : List A → Set
Distinct []       = ⊤
Distinct (x ∷ xs) = (x ∈ xs → ⊥) × Distinct xs

private
  either : (xs ys : List A) {a : A} → a ∈ (xs ++ ys) → (a ∈ xs) ⊎ (a ∈ ys)
  either []       ys p       = inr p
  either (x ∷ xs) ys (inl e) = inl (inl e)
  either (x ∷ xs) ys (inr p) = by (either xs ys p)
    where
    by : (_ ∈ xs) ⊎ (_ ∈ ys) → (_ ∈ (x ∷ xs)) ⊎ (_ ∈ ys)
    by (inl q) = inl (inr q)
    by (inr q) = inr q

distinct-++ : (xs ys : List A) → Distinct xs → Distinct ys → ((a : A) → a ∈ xs → a ∈ ys → ⊥) → Distinct (xs ++ ys)
distinct-++ []       ys _        e h = e
distinct-++ (x ∷ xs) ys (o , d) e h = (λ p → by (either xs ys p)) , distinct-++ xs ys d e (λ a p → h a (inr p))
  where
  by : (x ∈ xs) ⊎ (x ∈ ys) → ⊥
  by (inl p) = o p
  by (inr p) = h x (inl refl) p

private
  in-each : (f : A → B) (xs : List A) (b : B) → b ∈ each-of f xs → Σ A λ a → (a ∈ xs) × (f a ≡ b)
  in-each f (x ∷ xs) b (inl e) = x , inl refl , e
  in-each f (x ∷ xs) b (inr p) = let a , q , e = in-each f xs b p in a , inr q , e

  names-each : (f : A → B) (xs : Family A m) → names (each f xs) ≡ each-of f (names xs)
  names-each {m = zero}  f _        = refl
  names-each {m = suc m} f (xs , x) = cong (f x ∷_) (names-each f xs)

  older-same : {x y : Var n} → _≡_ {A = Var (suc n)} (inr x) (inr y) → x ≡ y
  older-same {n = n} {x} e = cong back e
    where
    back : Var (suc n) → Var n
    back (inl _) = x
    back (inr y) = y

  not-newest : {x : Var n} → _≡_ {A = Var (suc n)} (inr x) (inl tt) → ⊥
  not-newest {n = n} e = subst Older e tt
    where
    Older : Var (suc n) → Set
    Older (inl _) = ⊥
    Older (inr _) = ⊤

  all-older : (xs : List (Var n)) → Distinct xs → Distinct (each-of {B = Var (suc n)} inr xs)
  all-older []       _       = tt
  all-older (x ∷ xs) (o , d) = (λ p → let a , q , e = in-each inr xs (inr x) p in o (subst (_∈ xs) (older-same e) q)) , all-older xs d

everyone-once : (n : Nat) → Distinct (names (everyone n))
everyone-once zero    = tt
everyone-once (suc n) = subst (λ xs → Distinct (inl tt ∷ xs)) (sym (names-each inr (everyone n)))
  ((λ p → let a , _ , e = in-each inr (names (everyone n)) (inl tt) p in not-newest e) , all-older (names (everyone n)) (everyone-once n))

module _ (ns : Family Nat n) (t : Ledger n) where

  private
    near-in : (i : Var n) (ms : List (Var n)) (a : Var n) → a ∈ near t i ms → a ∈ ms
    near-in i (m ∷ ms) a = by (apart t m i)
      where
      by : (b : Bool) → a ∈ choose b (near t i ms) (m ∷ near t i ms) → a ∈ (m ∷ ms)
      by true  p       = inr (near-in i ms a p)
      by false (inl e) = inl e
      by false (inr p) = inr (near-in i ms a p)

    near-once : (i : Var n) (ms : List (Var n)) → Distinct ms → Distinct (near t i ms)
    near-once i []       _       = tt
    near-once i (m ∷ ms) (o , d) = by (apart t m i)
      where
      by : (b : Bool) → Distinct (choose b (near t i ms) (m ∷ near t i ms))
      by true  = near-once i ms d
      by false = (λ p → o (near-in i ms m p)) , near-once i ms d

    -- What holds for all that single groups give
    all-below : (P : B → Set) (f : Var n → Groups d (Var n) → List B) → ((i : Var n) (g : Groups d (Var n)) (b : B) → b ∈ f i g → P b) → (gs : Groups (suc d) (Var n)) (b : B) → b ∈ below f gs → P b
    all-below P f h ((i , g) ∷ gs) b p = by (either (f i g) (below f gs) p)
      where
      by : (b ∈ f i g) ⊎ (b ∈ below f gs) → P b
      by (inl q) = h i g b q
      by (inr q) = all-below P f h gs b q

    all-those : (P : B → Set) (p : Var n → Bool) (f : Var n → B) → ((m : Var n) → P (f m)) → (gs : Groups 1 (Var n)) (b : B) → b ∈ those p f gs → P b
    all-those P p f h ((m , _) ∷ gs) b = by (p m)
      where
      by : (c : Bool) → b ∈ choose c (f m ∷ those p f gs) (those p f gs) → P b
      by true  (inl e) = subst P e (h m)
      by true  (inr q) = all-those P p f h gs b q
      by false q       = all-those P p f h gs b q

    all-if : (P : B → Set) (c : Bool) {xs : List B} → ((b : B) → b ∈ xs → P b) → (b : B) → b ∈ choose c xs [] → P b
    all-if P true  h b p = h b p
    all-if P false h b ()

    -- `tag` tells from which member something comes.
    from-one : (tag : B → Var n) (f : Var n → Groups d (Var n) → List B) → ((i : Var n) (g : Groups d (Var n)) (b : B) → b ∈ f i g → tag b ≡ i) →
               (ms : List (Var n)) (b : B) → b ∈ below f (groups t (suc d) ms) → tag b ∈ ms
    from-one {d = d} tag f h (i ∷ ms) b p = by (either (f i (groups t d (near t i ms))) (below f (groups t (suc d) ms)) p)
      where
      by : _ → tag b ∈ (i ∷ ms)
      by (inl q) = inl (sym (h i _ b q))
      by (inr q) = inr (from-one tag f h ms b q)

    below-once : (tag : B → Var n) (f : Var n → Groups d (Var n) → List B) → ((i : Var n) (g : Groups d (Var n)) (b : B) → b ∈ f i g → tag b ≡ i) →
                 ((i : Var n) (ks : List (Var n)) → Distinct ks → Distinct (f i (groups t d ks))) → (ms : List (Var n)) → Distinct ms → Distinct (below f (groups t (suc d) ms))
    below-once         tag f h o []       _       = tt
    below-once {d = d} tag f h o (i ∷ ms) (u , v) = distinct-++ (f i (groups t d (near t i ms))) (below f (groups t (suc d) ms))
      (o i (near t i ms) (near-once i ms v)) (below-once tag f h o ms v) λ b p q → u (subst (_∈ ms) (h i _ b p) (from-one tag f h ms b q))

    those-once : (tag : B → Var n) (p : Var n → Bool) (f : Var n → B) → ((m : Var n) → tag (f m) ≡ m) → (ms : List (Var n)) → Distinct ms → Distinct (those p f (groups t 1 ms))
    those-once tag p f h []       _       = tt
    those-once tag p f h (m ∷ ms) (o , d) = by (p m)
      where
      its : (b : _) (ks : List (Var n)) → b ∈ those p f (groups t 1 ks) → tag b ∈ ks
      its b (k ∷ ks) = one (p k)
        where
        one : (c : Bool) → b ∈ choose c (f k ∷ those p f (groups t 1 ks)) (those p f (groups t 1 ks)) → tag b ∈ (k ∷ ks)
        one true  (inl e) = inl (trans (sym (h k)) (cong tag e))
        one true  (inr q) = inr (its b ks q)
        one false q       = inr (its b ks q)
      by : (c : Bool) → Distinct (choose c (f m ∷ those p f (groups t 1 ms)) (those p f (groups t 1 ms)))
      by true  = (λ q → o (subst (_∈ ms) (h m) (its (f m) ms q))) , those-once tag p f h ms d
      by false = those-once tag p f h ms d

    if-once : (c : Bool) {xs : List B} → Distinct xs → Distinct (choose c xs [])
    if-once true  d = d
    if-once false _ = tt

    -- The parts of `uncovered-in`
    with-k : (i j k : Var n) → Groups 1 (Var n) → List (Four n)
    with-k i j k ms = choose (some-in ns t (triple k j i)) (those (with-first ns t k j i) (λ m → four m k j i) ms) []

    with-j : (i j : Var n) → Groups 2 (Var n) → List (Four n)
    with-j i j = below (with-k i j)

    with-i : (i : Var n) → Groups 3 (Var n) → List (Four n)
    with-i i = below (with-j i)

    its-k : (i j k : Var n) (g : Groups 1 (Var n)) (f : Four n) → f ∈ with-k i j k g → (Four.b f ≡ k) × ((Four.c f ≡ j) × (Four.e f ≡ i))
    its-k i j k g = all-if (λ f → (Four.b f ≡ k) × ((Four.c f ≡ j) × (Four.e f ≡ i))) (some-in ns t (triple k j i))
      (all-those (λ f → (Four.b f ≡ k) × ((Four.c f ≡ j) × (Four.e f ≡ i))) (with-first ns t k j i) (λ m → four m k j i) (λ _ → refl , refl , refl) g)

    its-j : (i j : Var n) (g : Groups 2 (Var n)) (f : Four n) → f ∈ with-j i j g → (Four.c f ≡ j) × (Four.e f ≡ i)
    its-j i j = all-below (λ f → (Four.c f ≡ j) × (Four.e f ≡ i)) (with-k i j) (λ k g f p → snd (its-k i j k g f p))

    its-i : (i : Var n) (g : Groups 3 (Var n)) (f : Four n) → f ∈ with-i i g → Four.e f ≡ i
    its-i i = all-below (λ f → Four.e f ≡ i) (with-j i) (λ j g f p → snd (its-j i j g f p))

  candidates-once : Distinct (uncovered-in ns t (all-groups t))
  candidates-once = below-once Four.e with-i its-i
    (λ i js o → below-once Four.c (with-j i) (λ j g f p → fst (its-j i j g f p))
      (λ j ks o → below-once Four.b (with-k i j) (λ k g f p → fst (its-k i j k g f p))
        (λ k ms o → if-once (some-in ns t (triple k j i)) (those-once Four.a (with-first ns t k j i) (λ m → four m k j i) (λ _ → refl) ms o)) ks o) js o)
    (names (everyone n)) (everyone-once n)

------------------------------------------------------------------------
-- 2. What the verdict lacks has no answer.

private
  first-missing : (ns : Family Nat n) (t : Ledger n) (qs : List (Question n)) (q : Question n) (rs : List (Question n)) → missing (read ns t qs) ≡ q ∷ rs → unasked ns t q ≡ true
  first-missing ns t []       q rs ()
  first-missing ns t (p ∷ qs) q rs = by (unasked ns t p) refl
    where
    by : (b : Bool) → unasked ns t p ≡ b → missing (one-more-read ns t p (read ns t qs) b) ≡ q ∷ rs → unasked ns t q ≡ true
    by true  o e = trans (cong (unasked ns t) (sym (cong (λ { [] → p ; (r ∷ _) → r }) e))) o
    by false _ e = first-missing ns t qs q rs e

  -- Which parts a verdict comes from
  from-lacking : (ns : Family Nat n) (t : Ledger n) (w : Nat) (fs : List (Five n)) (P R : Reading n) (S : Sum₄ n) (q : Question n) (qs : List (Question n)) →
                 ((p : Question n) (ps : List (Question n)) → missing P ≡ p ∷ ps → unasked ns t p ≡ true) → ((p : Question n) (ps : List (Question n)) → missing R ≡ p ∷ ps → unasked ns t p ≡ true) →
                 decided w fs P R S ≡ lacking q qs → unasked ns t q ≡ true
  from-lacking {n = n} ns t w fs P R S q qs = by fs P R S
    where
    its-first : (p : Question n) {ps : List (Question n)} → _≡_ {A = Verdict n} (lacking p ps) (lacking q qs) → unasked ns t p ≡ true → unasked ns t q ≡ true
    its-first p e o = trans (cong (unasked ns t) (sym (cong (λ { (lacking r _) → r ; _ → p }) e))) o
    by : (fs : List (Five n)) (P R : Reading n) (S : Sum₄ n) → ((p : Question n) (ps : List (Question n)) → missing P ≡ p ∷ ps → unasked ns t p ≡ true) →
         ((p : Question n) (ps : List (Question n)) → missing R ≡ p ∷ ps → unasked ns t p ≡ true) → decided w fs P R S ≡ lacking q qs → unasked ns t q ≡ true
    by []      (reading _ (p ∷ ps)) (reading _ _)        _                h _ e = its-first p e (h p ps refl)
    by []      (reading _ [])       (reading _ (r ∷ rs)) _                _ h e = its-first r e (h r rs refl)
    by []      (reading _ [])       (reading _ [])       (sum₄ _ [])      _ _ ()
    by []      (reading _ [])       (reading _ [])       (sum₄ _ (_ ∷ _)) _ _ ()
    by (_ ∷ _) _                    _                    _                _ _ ()

  from-lacking₄ : (w : Nat) (fs : List (Five n)) (P R : Reading n) (S : Sum₄ n) (f : Four n) (gs : List (Four n)) → decided w fs P R S ≡ lacking₄ f gs → others S ≡ f ∷ gs
  from-lacking₄ w []      (reading _ (_ ∷ _)) (reading _ _)       _                 f gs ()
  from-lacking₄ w []      (reading _ [])      (reading _ (_ ∷ _)) _                 f gs ()
  from-lacking₄ w []      (reading _ [])      (reading _ [])      (sum₄ _ [])       f gs ()
  from-lacking₄ w []      (reading _ [])      (reading _ [])      (sum₄ _ (g ∷ hs)) f gs e = cong (λ { (lacking₄ x xs) → x ∷ xs ; _ → [] }) e
  from-lacking₄ w (_ ∷ _) _                   _                   _                 f gs ()

module _ (ns : Family Nat n) (t : Ledger n) (st : Answers n) where
  private
    G = all-groups t

  lacking-open : (q : Question n) (qs : List (Question n)) → verdict ns t st ≡ lacking q qs → unasked ns t q ≡ true
  lacking-open q qs = from-lacking ns t _ _ (read ns t (pairs-in G)) (read ns t (triples-in G)) _ q qs (first-missing ns t (pairs-in G)) (first-missing ns t (triples-in G))

  lacking-others : (f : Four n) (fs : List (Four n)) → verdict ns t st ≡ lacking₄ f fs → others (add-up ns t st (uncovered-in ns t G)) ≡ f ∷ fs
  lacking-others = from-lacking₄ _ _ (read ns t (pairs-in G)) (read ns t (triples-in G)) _

  -- Those that are lacking are candidates without an answer.
  others-in : (fs : List (Four n)) (f : Four n) → f ∈ others (add-up ns t st fs) → (f ∈ fs) × (answer-to st f ≡ nothing)
  others-in (g ∷ fs) f = by (answer-to st g) refl
    where
    by : (a : Maybe Nat) → answer-to st g ≡ a → f ∈ others (one-more ns t st g (add-up ns t st fs) a) → (f ∈ (g ∷ fs)) × (answer-to st f ≡ nothing)
    by (just _) _ p       = let q , o = others-in fs f p in inr q , o
    by nothing  e (inl i) = inl i , subst (λ g → answer-to st g ≡ nothing) i e
    by nothing  e (inr p) = let q , o = others-in fs f p in inr q , o

  others-once : (fs : List (Four n)) → Distinct fs → Distinct (others (add-up ns t st fs))
  others-once []       _       = tt
  others-once (g ∷ fs) (o , d) = by (answer-to st g)
    where
    by : (a : Maybe Nat) → Distinct (others (one-more ns t st g (add-up ns t st fs) a))
    by (just _) = others-once fs d
    by nothing  = (λ p → o (fst (others-in fs g p))) , others-once fs d

------------------------------------------------------------------------
-- 3. Some of a list, and the fours that have answers

private
  in-first : (b : Nat) (xs : List A) (a : A) → a ∈ first b xs → a ∈ xs
  in-first (suc b) (x ∷ xs) a (inl e) = inl e
  in-first (suc b) (x ∷ xs) a (inr p) = inr (in-first b xs a p)

  first-once : (b : Nat) (xs : List A) → Distinct xs → Distinct (first b xs)
  first-once zero    xs       _       = tt
  first-once (suc b) []       _       = tt
  first-once (suc b) (x ∷ xs) (o , d) = (λ p → o (in-first b xs x p)) , first-once b xs d

  first-size : (b : Nat) (xs : List A) → size (first b xs) ≤ b
  first-size zero    xs       = tt
  first-size (suc b) []       = tt
  first-size (suc b) (x ∷ xs) = first-size b xs

  size-++ : (xs ys : List A) → size (xs ++ ys) ≡ size xs + size ys
  size-++ []       ys = refl
  size-++ (x ∷ xs) ys = cong suc (size-++ xs ys)

  at-most-more : (a b c : Nat) → a ≤ b → (a + c) ≤ (b + c)
  at-most-more zero    zero    c h = ≤-refl c
  at-most-more zero    (suc b) c h = ≤-trans c (b + c) (suc (b + c)) (at-most-more zero b c tt) (next (b + c))
    where
    next : (m : Nat) → m ≤ suc m
    next zero    = tt
    next (suc m) = next m
  at-most-more (suc a) zero    c ()
  at-most-more (suc a) (suc b) c h = at-most-more a b c h

fours-of : Answers n → List (Four n)
fours-of []             = []
fours-of ((f , _) ∷ st) = f ∷ fours-of st

private
  same-var-itself : (n : Nat) (a : Var n) → same-var n a a ≡ true
  same-var-itself (suc n) (inl _) = refl
  same-var-itself (suc n) (inr a) = same-var-itself n a

same-four-itself : (f : Four n) → same-four f f ≡ true
same-four-itself {n} (four a b c e) rewrite same-var-itself n a | same-var-itself n b | same-var-itself n c = same-var-itself n e

-- One without an answer isn't among them.
no-answer : (st : Answers n) (f : Four n) → answer-to st f ≡ nothing → f ∈ fours-of st → ⊥
no-answer []             f _ ()
no-answer ((g , v) ∷ st) f e p = by (same-four f g) refl e p
  where
  there : Maybe Nat → Set
  there (just _) = ⊤
  there nothing  = ⊥
  by : (b : Bool) → same-four f g ≡ b → choose b (just v) (answer-to st f) ≡ nothing → f ∈ (g ∷ fours-of st) → ⊥
  by true  _ e _       = subst there e tt
  by false z e (inl i) = no (trans (sym (same-four-itself f)) (subst (λ g → same-four f g ≡ false) i z))
    where
    no : true ≡ false → ⊥
    no ()
  by false _ e (inr q) = no-answer st f e q

module _ (how : List (Four n) → Plan n) (as : Family (Block j) n) (ns : Family Nat n) where
  open Turns how as ns
  open Solve joint tuples as ns using (solved)

  -- Whatever the groups are, the new answers are those of fresh joins.
  pay₄-is : (fs : List (Four n)) (st : Answers n) → pay₄ fs st ≡ solve-all as fs ++ st
  pay₄-is fs st = trans (cong (λ vs → with-replies fs vs st) (batch-right as (how fs) fs)) (go fs)
    where
    go : (fs : List (Four n)) → with-replies fs (fresh-all as fs) st ≡ solve-all as fs ++ st
    go []       = refl
    go (f ∷ fs) = cong ((f , fresh as f) ∷_) (go fs)

  fours-paid : (fs : List (Four n)) (st : Answers n) → fours-of (pay₄ fs st) ≡ fs ++ fours-of st
  fours-paid fs st = trans (cong fours-of (pay₄-is fs st)) (go fs)
    where
    go : (fs : List (Four n)) → fours-of (solve-all as fs ++ st) ≡ fs ++ fours-of st
    go []       = refl
    go (f ∷ fs) = cong (f ∷_) (go fs)

  ----------------------------------------------------------------------
  -- 4. What a look leaves as it is, and what its stand says

  private
    look-ledger : (t : Ledger n) (st : Answers n) (k : Limits) (qs : List (Question n)) (b : Bool) → ledger (look-if ns t st k qs b) ≡ t
    look-ledger t st k qs true  = refl
    look-ledger t st k qs false = refl

    look-answers : (t : Ledger n) (st : Answers n) (k : Limits) (qs : List (Question n)) (b : Bool) → answers (look-if ns t st k qs b) ≡ st
    look-answers t st k qs true  = refl
    look-answers t st k qs false = refl

    look-paid : (t : Ledger n) (st : Answers n) (k : Limits) (qs : List (Question n)) (b : Bool) → paid (look-if ns t st k qs b) ≡ qs
    look-paid t st k qs true  = refl
    look-paid t st k qs false = refl

  -- What is lacking is what the verdict on this state lacks.
  Fits : State n → Set
  Fits s = ((q : Question n) (qs : List (Question n)) → stand s ≡ lacks q qs → verdict ns (ledger s) (answers s) ≡ lacking q qs)
         × ((f : Four n) (fs : List (Four n)) → stand s ≡ lacks₄ f fs → verdict ns (ledger s) (answers s) ≡ lacking₄ f fs)

  private
    look-fits : (t : Ledger n) (st : Answers n) (k : Limits) (qs : List (Question n)) (b : Bool) → Fits (look-if ns t st k qs b)
    look-fits t st k qs true  = (λ _ _ ()) , λ _ _ ()
    look-fits t st k qs false = by (verdict ns t st) (at-least ns t st)
      where
      by : (v : Verdict n) (l : Nat) → ((q : Question n) (ps : List (Question n)) → stand (read-into t st k qs (v , l)) ≡ lacks q ps → v ≡ lacking q ps)
                                    × ((f : Four n) (fs : List (Four n)) → stand (read-into t st k qs (v , l)) ≡ lacks₄ f fs → v ≡ lacking₄ f fs)
      by v l = on (meets (closed-by v l k)) v
        where
        on : (c : Bool) (v : Verdict n) → ((q : Question n) (ps : List (Question n)) → unless c (stand-of v) ≡ lacks q ps → v ≡ lacking q ps)
                                        × ((f : Four n) (fs : List (Four n)) → unless c (stand-of v) ≡ lacks₄ f fs → v ≡ lacking₄ f fs)
        on true  v                = (λ _ _ ()) , λ _ _ ()
        on false (number-is _)    = (λ _ _ ()) , λ _ _ ()
        on false (five-share _ _) = (λ _ _ ()) , λ _ _ ()
        on false (lacking q qs)   = (λ _ _ e → cong (λ { (lacks p ps) → lacking p ps ; _ → lacking q qs }) e) , λ _ _ ()
        on false (lacking₄ f fs)  = (λ _ _ ()) , λ _ _ e → cong (λ { (lacks₄ g gs) → lacking₄ g gs ; _ → lacking₄ f fs }) e

  ----------------------------------------------------------------------
  -- 5. The payments, over any turns

  private
    Have : Ledger n → List (Question n) → Set
    Have = AllHave joint tuples as ns

    none-like : (t : Ledger n) (q : Question n) (ps : List (Question n)) → unasked ns t q ≡ true → Have t ps → NoneLike q ps
    none-like t q []       u h        = tt
    none-like t q (p ∷ ps) u (h , hs) = not-again joint tuples as ns t q p u h , none-like t q ps u hs

    pay-once : (b : Nat) (qs : List (Question n)) (t : Ledger n) (ps : List (Question n)) → Have t ps → AllUnlike ps → let t′ , ps′ = pay b qs t ps in Have t′ ps′ × AllUnlike ps′
    pay-once zero    qs       t ps h d = h , d
    pay-once (suc b) []       t ps h d = h , d
    pay-once (suc b) (q ∷ qs) t ps h d = by (unasked ns t q) refl
      where
      by : (c : Bool) → unasked ns t q ≡ c → let t′ , ps′ = pay-if b q qs t ps c in Have t′ ps′ × AllUnlike ps′
      by true  o = pay-once b qs (solved t q) (q ∷ ps) (has-now joint tuples as ns t q , all-still joint tuples as ns t q ps h) (none-like t q ps o h , d)
      by false _ = pay-once (suc b) qs t ps h d

    pay-size : (b : Nat) (qs : List (Question n)) (t : Ledger n) (ps : List (Question n)) → size (snd (pay b qs t ps)) ≤ b + size ps
    pay-size zero    qs       t ps = ≤-refl (size ps)
    pay-size (suc b) []       t ps = at-most-more 0 (suc b) (size ps) tt
    pay-size (suc b) (q ∷ qs) t ps = by (unasked ns t q)
      where
      by : (c : Bool) → size (snd (pay-if b q qs t ps c)) ≤ suc (b + size ps)
      by true  = subst (size (snd (pay b qs (solved t q) (q ∷ ps))) ≤_) (suc-out b (size ps)) (pay-size b qs (solved t q) (q ∷ ps))
        where
        suc-out : (a c : Nat) → a + suc c ≡ suc (a + c)
        suc-out zero    c = refl
        suc-out (suc a) c = cong suc (suc-out a c)
      by false = pay-size (suc b) qs t ps

    pay-more : (b : Nat) (qs : List (Question n)) (t : Ledger n) (ps : List (Question n)) → size ps ≤ size (snd (pay b qs t ps))
    pay-more zero    qs       t ps = ≤-refl (size ps)
    pay-more (suc b) []       t ps = ≤-refl (size ps)
    pay-more (suc b) (q ∷ qs) t ps = by (unasked ns t q)
      where
      by : (c : Bool) → size ps ≤ size (snd (pay-if b q qs t ps c))
      by true  = ≤-trans (size ps) (suc (size ps)) _ (at-most-more 0 1 (size ps) tt) (pay-more b qs (solved t q) (q ∷ ps))
      by false = pay-more (suc b) qs t ps

  record Kept (s : State n) : Set where
    field
      have   : Have (ledger s) (paid s)
      unlike : AllUnlike (paid s)
      once   : Distinct (fours-of (answers s))
      fits   : Fits s
  open Kept

  private
    look-keeps : (t : Ledger n) (st : Answers n) (k : Limits) (qs : List (Question n)) → Have t qs → AllUnlike qs → Distinct (fours-of st) → Kept (look ns t st k qs)
    look-keeps t st k qs h u o = by (meets k)
      where
      by : (b : Bool) → Kept (look-if ns t st k qs b)
      by true  = record { have = h ; unlike = u ; once = o ; fits = look-fits t st k qs true }
      by false = record { have = h ; unlike = u ; once = o ; fits = look-fits t st k qs false }

    threes-keep : (b : Nat) (s : State n) → Kept s → Kept (threes b s)
    threes-keep zero    s h = h
    threes-keep (suc b) s@(state t st k (lacks q qs) ps)  h = let h′ , u′ = pay-once (suc b) (q ∷ qs) t ps (have h) (unlike h) in look-keeps _ st k _ h′ u′ (once h)
    threes-keep (suc b) s@(state _ _ _ settled _)      h = h
    threes-keep (suc b) s@(state _ _ _ (too-many _) _) h = h
    threes-keep (suc b) s@(state _ _ _ (lacks₄ _ _) _) h = h

    fours-keep : (b : Nat) (s : State n) → Kept s → Kept (fours b s)
    fours-keep zero    s h = h
    fours-keep (suc b) s@(state t st k (lacks₄ f fs) ps) h = look-keeps t _ k ps (have h) (unlike h)
        (subst Distinct (sym (fours-paid new st)) (distinct-++ new (fours-of st) (first-once (suc b) (f ∷ fs) (subst Distinct found (others-once ns t st C (candidates-once ns t)))) (once h)
          λ g p q → no-answer st g (snd (others-in ns t st C g (subst (g ∈_) (sym found) (in-first (suc b) (f ∷ fs) g p)))) q))
      where
      new = first (suc b) (f ∷ fs)
      C   = uncovered-in ns t (all-groups t)
      found : others (add-up ns t st C) ≡ f ∷ fs
      found = lacking-others ns t st f fs (snd (fits h) f fs refl)
    fours-keep (suc b) s@(state _ _ _ settled _)      h = h
    fours-keep (suc b) s@(state _ _ _ (too-many _) _) h = h
    fours-keep (suc b) s@(state _ _ _ (lacks _ _) _)  h = h

  turns-keep : (gs : List (Nat × Nat)) (s : State n) → Kept s → Kept (turns gs s)
  turns-keep []             s h = h
  turns-keep ((b , b₄) ∷ gs) s h = turns-keep gs _ (fours-keep b₄ (threes b s) (threes-keep b s h))

  -- `ps` was paid before, and has its answers in the ledger.
  begin-keeps : (t : Ledger n) (k : Limits) (ps : List (Question n)) → Have t ps → AllUnlike ps → Kept (begin t k ps)
  begin-keeps t k ps h u = look-keeps t [] k ps h u tt

  module _ (t : Ledger n) (k : Limits) (ps : List (Question n)) (h : Have t ps) (u : AllUnlike ps) (gs : List (Nat × Nat)) where

    threes-once : AllUnlike (paid (turns gs (begin t k ps)))
    threes-once = unlike (turns-keep gs _ (begin-keeps t k ps h u))

    fours-once : Distinct (fours-of (answers (turns gs (begin t k ps))))
    fours-once = once (turns-keep gs _ (begin-keeps t k ps h u))

  ----------------------------------------------------------------------
  -- 6. Budgets

  private
    threes-within : (b : Nat) (s : State n) → (size (paid (threes b s)) ≤ b + size (paid s)) × (answers (threes b s) ≡ answers s)
    threes-within zero    s = ≤-refl (size (paid s)) , refl
    threes-within (suc b) (state t st k (lacks q qs) ps) = subst (λ xs → size xs ≤ suc b + size ps) (sym (look-paid _ st k _ (meets k))) (pay-size (suc b) (q ∷ qs) t ps) , look-answers _ st k _ (meets k)
    threes-within (suc b) (state _ _ _ settled ps)      = at-most-more 0 (suc b) (size ps) tt , refl
    threes-within (suc b) (state _ _ _ (too-many _) ps) = at-most-more 0 (suc b) (size ps) tt , refl
    threes-within (suc b) (state _ _ _ (lacks₄ _ _) ps) = at-most-more 0 (suc b) (size ps) tt , refl

    paid₄ : State n → Nat
    paid₄ s = size (fours-of (answers s))

    fours-within : (b : Nat) (s : State n) → (paid₄ (fours b s) ≤ b + paid₄ s) × (paid (fours b s) ≡ paid s)
    fours-within zero    s = ≤-refl (paid₄ s) , refl
    fours-within (suc b) (state t st k (lacks₄ f fs) ps) = subst (_≤ suc b + size (fours-of st)) (sym counted) (at-most-more (size new) (suc b) (size (fours-of st)) (first-size (suc b) (f ∷ fs))) , look-paid t _ k ps (meets k)
      where
      new = first (suc b) (f ∷ fs)
      counted : size (fours-of (answers (look ns t (pay₄ new st) k ps))) ≡ size new + size (fours-of st)
      counted = trans (cong (λ x → size (fours-of x)) (look-answers t _ k ps (meets k))) (trans (cong size (fours-paid new st)) (size-++ new (fours-of st)))
    fours-within (suc b) (state _ st _ settled _)      = at-most-more 0 (suc b) (size (fours-of st)) tt , refl
    fours-within (suc b) (state _ st _ (too-many _) _) = at-most-more 0 (suc b) (size (fours-of st)) tt , refl
    fours-within (suc b) (state _ st _ (lacks _ _) _)  = at-most-more 0 (suc b) (size (fours-of st)) tt , refl

  -- In a turn
  within : (b b₄ : Nat) (s : State n) → (size (paid (turn (b , b₄) s)) ≤ b + size (paid s)) × (size (fours-of (answers (turn (b , b₄) s))) ≤ b₄ + size (fours-of (answers s)))
  within b b₄ s = subst (λ xs → size xs ≤ b + size (paid s)) (sym (snd (fours-within b₄ (threes b s)))) (fst (threes-within b s))
                , subst (λ x → paid₄ (fours b₄ (threes b s)) ≤ b₄ + size (fours-of x)) (snd (threes-within b s)) (fst (fours-within b₄ (threes b s)))

  -- Something is paid, if there is a budget for what is lacking.
  goes-on : (b : Nat) (s : State n) → Kept s → (q : Question n) (qs : List (Question n)) → stand s ≡ lacks q qs → suc (size (paid s)) ≤ size (paid (threes (suc b) s))
  goes-on b (state t st k (lacks q qs) ps) h _ _ _ = subst (λ xs → suc (size ps) ≤ size xs) (sym (look-paid _ st k _ (meets k)))
    (subst (λ c → suc (size ps) ≤ size (snd (pay-if b q qs t ps c))) (sym (lacking-open ns t st q qs (fst (fits h) q qs refl))) (pay-more b qs (solved t q) (q ∷ ps)))
  goes-on b (state _ _ _ settled _) _ _ _ ()
  goes-on b (state _ _ _ (too-many _) _) _ _ _ ()
  goes-on b (state _ _ _ (lacks₄ _ _) _) _ _ _ ()

  goes-on₄ : (b : Nat) (s : State n) (f : Four n) (fs : List (Four n)) → stand s ≡ lacks₄ f fs → suc (size (fours-of (answers s))) ≤ size (fours-of (answers (fours (suc b) s)))
  goes-on₄ b (state t st k (lacks₄ f fs) ps) _ _ _ = subst (λ x → suc (size (fours-of st)) ≤ size (fours-of x)) (sym (look-answers t _ k ps (meets k)))
    (subst (suc (size (fours-of st)) ≤_) (sym (trans (cong size (fours-paid (f ∷ first b fs) st)) (cong suc (size-++ (first b fs) (fours-of st))))) (at-most-more 0 (size (first b fs)) (size (fours-of st)) tt))
  goes-on₄ b (state _ _ _ settled _) _ _ ()
  goes-on₄ b (state _ _ _ (too-many _) _) _ _ ()
  goes-on₄ b (state _ _ _ (lacks _ _) _) _ _ ()
