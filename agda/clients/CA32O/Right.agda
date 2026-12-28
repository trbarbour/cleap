{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32O, the theorems, for every equation, fuel, start, and every finite list of grants.
--
--   `accounts`      whoever answers, and however it ends: the grants are the used ones and the unused ones,
--                   each used one is positive and gave a page, the rows that were given out are those of one
--                   page of that length in all, and the end is right (`Rightly`);
--   `few-pages-along` there are at most as many pages as rows were left, whoever answers;
--   `goes-far`      and the next number has grown by at least their number;
--   `has-all`       with right answers and positive grants, it comes to the last row if the grants in all are
--                   as many as the rows that are left;
--   `too-little`    and if they are less, it doesn't, and gives out exactly that many rows;
--   `nobody-asked`  a grant of 0 has no question, and a list of nothing else gives nothing;
--   `without-zeros` taking them out leaves the sum;
--   `one-length`    with equal grants it is CA31O's `fetch`;
--   `other-fuel`    a page for another fuel is refused, whatever its rows are;
--   `from-the-start` a new sequence begins right, whoever answers.
module CA32O.Right where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (Status ; Outcome ; answers ; _≤_ ; ≤-refl)
open import CA13D.Arithmetic using (+-assoc ; +-zero)
open import CA13D.Draws using (request)
open import CA13D.General using (size)
open import CA19J.Runs using (≤-trans ; ≤-both)
open import CA25M.Updates using (skip)
open import CA29O.Page
open import CA29O.Right using (module Pages)
open import CA31O.Sequence
open import CA31O.Right
open import CA32O.Schedule
open import Agda.Builtin.Nat using (_==_)

-- No grant is 0.
Positive : List Nat → Set
Positive []           = ⊤
Positive (zero ∷ _)   = ⊥
Positive (suc _ ∷ ns) = Positive ns

count : {A : Set} → List A → Nat
count = size

without-zeros : (ns : List Nat) → Positive (positives ns) × (sum (positives ns) ≡ sum ns)
without-zeros []           = tt , refl
without-zeros (zero ∷ ns)  = without-zeros ns
without-zeros (suc n ∷ ns) = fst (without-zeros ns) , cong (suc n +_) (snd (without-zeros ns))

-- Whoever answers isn't asked.
nobody-asked : (answer : Question → Page) (q : Question) (next : Nat) (e : Status) (ns : List Nat)
             → along answer (zero ∷ ns) (so-far q next true e) ≡ no-grant (so-far q next true e) ns
nobody-asked answer q next e ns = refl

private
  variable
    A : Set

  ++-assoc : (us vs ws : List A) → (us ++ vs) ++ ws ≡ us ++ (vs ++ ws)
  ++-assoc []       vs ws = refl
  ++-assoc (u ∷ us) vs ws = cong (u ∷_) (++-assoc us vs ws)

  ++-[] : (vs : List A) → vs ++ [] ≡ vs
  ++-[] []       = refl
  ++-[] (v ∷ vs) = cong (v ∷_) (++-[] vs)

  size-++ : (us vs : List A) → size (us ++ vs) ≡ size us + size vs
  size-++ []       vs = refl
  size-++ (u ∷ us) vs = cong suc (size-++ us vs)

  +-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
  +-suc zero    b = refl
  +-suc (suc a) b = cong suc (+-suc a b)

  -- After a page of k rows at most r are left, if there were at most k + r.
  rest-in : (k r : Nat) (vs : List A) → size vs ≤ k + r → size (skip (size (take k vs)) vs) ≤ r
  rest-in zero    r vs       l = l
  rest-in (suc k) r []       l = tt
  rest-in (suc k) r (v ∷ vs) l = rest-in k r vs l

  -- And if there were more, the page is full, and more than r are left.
  full : (k r : Nat) (vs : List A) → suc (k + r) ≤ size vs → (size (take k vs) ≡ k) × (suc r ≤ size (skip (size (take k vs)) vs))
  full zero    r vs       l = refl , l
  full (suc k) r (v ∷ vs) l = cong suc (fst (full k r vs l)) , snd (full k r vs l)

  some-left : (r : Nat) (vs : List A) → suc r ≤ size vs → any vs ≡ true
  some-left r (v ∷ vs) l = refl

  none-left : (vs : List A) → size vs ≤ 0 → any vs ≡ false
  none-left []       l = refl

  no : {B : Set} → true ≡ false → B
  no ()

------------------------------------------------------------------------
-- One fuel

module Scheduled (p t b c fuel : Nat) (o : Outcome Row) (is : o ≡ request (suc p) t b c fuel) (start : Nat) where
  open Sequences p t b c fuel o is start
  open Pages p t b c fuel o is

  private
    -- One page that passes
    goes-to : (m n : Nat) (h : Page) → verdict (next-question (said m) n) h ≡ nothing → (further (said m) n h ≡ said (m + n)) × (rows-to m ++ rows-of h ≡ rows-to (m + n))
    goes-to m n h e = trans (cong (further (said m) n) i) (said-further m n) , trans (cong (λ h → rows-to m ++ rows-of h) i) (rows-further m n)
      where i = accepted-page (next-to m) n h e

    then-left : (m n : Nat) → skip (size (take n (left m))) (left m) ≡ left (m + n)
    then-left m n = trans (skip-more (next-to m) (size (take n (left m))) (answers o)) (cong (λ i → skip i (answers o)) (cong next-in (said-further m n)))
      where
      next-in : So-far → Nat
      next-in (so-far _ next _ _) = next
      skip-more : (i j : Nat) (vs : List A) → skip j (skip i vs) ≡ skip (i + j) vs
      skip-more zero    j       vs       = refl
      skip-more (suc i) zero    []       = refl
      skip-more (suc i) (suc j) []       = refl
      skip-more (suc i) j       (v ∷ vs) = skip-more i j vs

  --------------------------------------------------------------------
  -- Whoever answers

  -- Why it ends, after pages with m rows in all
  Rightly : Nat → Taken → Set
  Rightly m (_ then x)                    = Rightly m x
  Rightly m (no-more-rows _ _)            = (more-after m ≡ false) × (rows-to m ≡ skip start (answers o))
  Rightly m (used-up _)                   = more-after m ≡ true
  Rightly m (no-grant _ _)                = more-after m ≡ true
  Rightly m (wrong _ _ [])                = ⊥
  Rightly m (wrong _ _ (zero ∷ _))        = ⊥
  Rightly m (wrong _ _ (suc _ ∷ _))       = more-after m ≡ true

  record Accounts (m : Nat) (ns : List Nat) (x : Taken) : Set where
    field
      used     : List Nat
      in-two   : used ++ unused x ≡ ns
      positive : Positive used
      each     : count used ≡ pages x
      rows     : rows-to m ++ given x ≡ rows-to (m + sum used)
      so       : reached x ≡ said (m + sum used)
      rightly  : Rightly (m + sum used) x

  private
    -- No page came.
    at-once : (m : Nat) (ns : List Nat) (x : Taken) → unused x ≡ ns → 0 ≡ pages x → given x ≡ [] → reached x ≡ said m → Rightly m x → Accounts m ns x
    at-once m ns x u e g r w = record
      { used = [] ; in-two = u ; positive = tt ; each = e ; rows = trans (cong (rows-to m ++_) g) (trans (++-[] (rows-to m)) (cong rows-to (sym (+-zero m))))
      ; so = trans r (cong said (sym (+-zero m))) ; rightly = subst (λ m → Rightly m x) (sym (+-zero m)) w }

    one-page : (m n : Nat) (ns : List Nat) (vs : List Row) (x : Taken) → rows-to m ++ vs ≡ rows-to (m + suc n) → Accounts (m + suc n) ns x → Accounts m (suc n ∷ ns) (vs then x)
    one-page m n ns vs x i a = record
      { used = suc n ∷ used ; in-two = cong (suc n ∷_) in-two ; positive = positive ; each = cong suc each
      ; rows = trans (sym (++-assoc (rows-to m) vs (given x))) (trans (cong (_++ given x) i) (trans rows (cong rows-to there)))
      ; so = trans so (cong said there) ; rightly = subst (λ m → Rightly m x) there rightly }
      where
      open Accounts a
      there : (m + suc n) + sum used ≡ m + (suc n + sum used)
      there = +-assoc m (suc n) (sum used)

  accounts : (answer : Question → Page) (ns : List Nat) (m : Nat) → Accounts m ns (along answer ns (said m))
  accounts answer ns m = by ns (more-after m) refl
    where
    by : (ns : List Nat) (d : Bool) → more-after m ≡ d → Accounts m ns (along-if answer d ns (said m))
    by ns           false e = at-once m ns _ refl refl refl refl (e , all-rows m e)
    by []           true  e = at-once m [] _ refl refl refl refl e
    by (zero ∷ ns)  true  e = at-once m _ _ refl refl refl refl e
    by (suc n ∷ ns) true  e = checked (verdict (next-question (said m) (suc n)) h) refl
      where
      h = answer (next-question (said m) (suc n))
      checked : (v : Maybe Refusal) → verdict (next-question (said m) (suc n)) h ≡ v → Accounts m (suc n ∷ ns) (along-with answer v n ns (said m) h)
      checked (just _) i = at-once m _ _ refl refl refl refl e
      checked nothing  i = one-page m n ns (rows-of h) _ (snd (goes-to m (suc n) h i))
        (subst (λ s → Accounts (m + suc n) ns (along answer ns s)) (sym (fst (goes-to m (suc n) h i))) (accounts answer ns (m + suc n)))

  private
    counted : (P : Nat → Taken → Set) → ((m : Nat) (x : Taken) → pages x ≡ 0 → reached x ≡ said m → P m x)
            → ((m k : Nat) (vs : List Row) (x : Taken) → more-after m ≡ true → P (m + suc k) x → P m (vs then x))
            → (answer : Question → Page) (ns : List Nat) (m : Nat) → P m (along answer ns (said m))
    counted P none one answer ns m = by ns (more-after m) refl
      where
      by : (ns : List Nat) (d : Bool) → more-after m ≡ d → P m (along-if answer d ns (said m))
      by ns           false e = none m _ refl refl
      by []           true  e = none m _ refl refl
      by (zero ∷ ns)  true  e = none m _ refl refl
      by (suc k ∷ ns) true  e = checked (verdict (next-question (said m) (suc k)) h) refl
        where
        h = answer (next-question (said m) (suc k))
        checked : (v : Maybe Refusal) → verdict (next-question (said m) (suc k)) h ≡ v → P m (along-with answer v k ns (said m) h)
        checked (just _) i = none m _ refl refl
        checked nothing  i = one m k _ _ e (subst (λ s → P (m + suc k) (along answer ns s)) (sym (fst (goes-to m (suc k) h i))) (counted P none one answer ns (m + suc k)))

  few-pages-along : (answer : Question → Page) (ns : List Nat) (m : Nat) → pages (along answer ns (said m)) ≤ size (left m)
  few-pages-along = counted (λ m x → pages x ≤ size (left m)) (λ m x e _ → subst (_≤ size (left m)) (sym e) tt)
    λ m k vs x e l → ≤-trans (suc (pages x)) (suc (size (left (m + suc k)))) (size (left m)) l (fewer-left m k e)

  next-in : So-far → Nat
  next-in (so-far _ next _ _) = next

  goes-far : (answer : Question → Page) (ns : List Nat) (m : Nat) → let x = along answer ns (said m) in next-to m + pages x ≤ next-in (reached x)
  goes-far = counted (λ m x → next-to m + pages x ≤ next-in (reached x)) (λ m x e r → subst (λ s → next-to m + pages x ≤ next-in s) (sym r) (subst (λ n → next-to m + n ≤ next-to m) (sym e) (subst (_≤ next-to m) (sym (+-zero (next-to m))) (≤-refl (next-to m)))))
    λ m k vs x e l → ≤-trans (next-to m + suc (pages x)) (next-to (m + suc k) + pages x) (next-in (reached x))
      (subst (_≤ next-to (m + suc k) + pages x) (sym (+-suc (next-to m) (pages x))) (≤-both (suc (next-to m)) (next-to (m + suc k)) (pages x) (pages x) (moves-on m k e) (≤-refl (pages x)))) l

  --------------------------------------------------------------------
  -- With right answers

  private
    honestly : (P : Nat → List Nat → Taken → Set) → ((m : Nat) (ns : List Nat) → more-after m ≡ false → P m ns (no-more-rows (said m) ns)) → ((m : Nat) → more-after m ≡ true → P m [] (used-up (said m)))
             → ((m n : Nat) (ns : List Nat) (x : Taken) → more-after m ≡ true → P (m + suc n) ns x → P m (suc n ∷ ns) (rows-of (right-page (said m) (suc n)) then x))
             → (ns : List Nat) (m : Nat) → Positive ns → P m ns (along honest ns (said m))
    honestly P at-end short one ns m a = by ns a (more-after m) refl
      where
      by : (ns : List Nat) → Positive ns → (d : Bool) → more-after m ≡ d → P m ns (along-if honest d ns (said m))
      by ns           a false e = at-end m ns e
      by []           a true  e = short m e
      by (zero ∷ ns)  () true e
      by (suc n ∷ ns) a true  e = subst (λ v → P m (suc n ∷ ns) (along-with honest v n ns (said m) h)) (sym (page-accepted (next-to m) (suc n)))
        (one m n ns _ e (subst (λ s → P (m + suc n) ns (along honest ns s)) (sym (said-further m (suc n))) (honestly P at-end short one ns (m + suc n) a)))
        where h = right-page (said m) (suc n)

  -- All rows from the start on were given out, at the end of the list or before.
  Has-all : Nat → List Nat → Taken → Set
  Has-all m ns x = size (left m) ≤ sum ns → rows-to m ++ given x ≡ skip start (answers o)

  has-all : (ns : List Nat) (m : Nat) → Positive ns → Has-all m ns (along honest ns (said m))
  has-all = honestly Has-all (λ m ns e l → trans (++-[] (rows-to m)) (all-rows m e)) (λ m e l → no (trans (sym e) (none-left (left m) l)))
    λ m n ns x e f l → trans (sym (++-assoc (rows-to m) (rows-of (right-page (said m) (suc n))) (given x))) (trans (cong (_++ given x) (rows-further m (suc n)))
      (f (subst (λ vs → size vs ≤ sum ns) (then-left m (suc n)) (rest-in (suc n) (sum ns) (left m) l))))

  Too-little : Nat → List Nat → Taken → Set
  Too-little m ns x = suc (sum ns) ≤ size (left m) → (size (given x) ≡ sum ns) × ((unused x ≡ []) × (reached x ≡ said (m + sum ns)))

  too-little : (ns : List Nat) (m : Nat) → Positive ns → Too-little m ns (along honest ns (said m))
  too-little = honestly Too-little (λ m ns e l → no (trans (sym (some-left (sum ns) (left m) l)) e)) (λ m e l → refl , (refl , cong said (sym (+-zero m))))
    λ m n ns x e f l → let g = full (suc n) (sum ns) (left m) l
                           r = f (subst (λ vs → suc (sum ns) ≤ size vs) (then-left m (suc n)) (snd g))
                       in trans (size-++ (rows-of (right-page (said m) (suc n))) (given x)) (trans (cong (_+ size (given x)) (fst g)) (cong (suc n +_) (fst r)))
                        , (fst (snd r) , trans (snd (snd r)) (cong said (+-assoc m (suc n) (sum ns))))

  --------------------------------------------------------------------
  -- At the start

  from-the-start : (answer : Question → Page) (ns : List Nat) (x : Taken) → from-zero answer p t b c fuel start ns ≡ begun x → Accounts 0 ns x
  from-the-start answer ns x = by (verdict (asks p t b c fuel start 0) g) refl
    where
    g = answer (asks p t b c fuel start 0)
    the-rows : Begun → Taken
    the-rows (begun x)     = x
    the-rows (not-begun _) = x
    by : (v : Maybe Refusal) → verdict (asks p t b c fuel start 0) g ≡ v → begun-if answer v ns g ≡ begun x → Accounts 0 ns x
    by nothing  e i = subst (Accounts 0 ns) (trans (cong (λ g → along answer ns (without-rows g)) (sym (accepted-page start 0 g e))) (cong the-rows i)) (accounts answer ns 0)
    by (just _) e ()

------------------------------------------------------------------------
-- Another fuel

private
  and-false : (d : Bool) → (d && false) ≡ false
  and-false true  = refl
  and-false false = refl

  and-is : (d : Bool) {e : Bool} → e ≡ false → (d && e) ≡ false
  and-is d refl = and-false d

private
  refused-by : {d : Bool} {r : Refusal} {v : Maybe Refusal} → d ≡ false → first-of d r v ≡ just r
  refused-by {r = r} {v} e = cong (λ d → first-of d r v) e

other-fuel : (p t b c fuel fuel′ start most : Nat) (vs : List Row) (next : Nat) (more : Bool) (end : Status) → (fuel′ == fuel) ≡ false
           → verdict (asks p t b c fuel start most) (page (asks p t b c fuel′ start most) vs next more end) ≡ just other-question
other-fuel p t b c fuel fuel′ start most vs next more end e = refused-by
  (and-is (p == p) (and-is (t == t) (and-is (b == b) (and-is (c == c) (cong (_&& ((start == start) && (most == most))) e)))))

------------------------------------------------------------------------
-- Equal grants

repeated : (pages grant : Nat) → List Nat
repeated zero    n = []
repeated (suc k) n = n ∷ repeated k n

as-fetching : Taken → Fetching
as-fetching (vs then x)        = vs then as-fetching x
as-fetching (no-more-rows s _) = no-more-rows s
as-fetching (used-up s)        = more-rows s
as-fetching (no-grant s _)     = standing-still s
as-fetching (wrong r _ _)      = wrong r

one-length : (answer : Question → Page) (k n : Nat) (s : So-far) → as-fetching (along answer (repeated k (suc n)) s) ≡ fetch answer k (suc n) s
one-length answer k n s@(so-far _ _ more _) = by k more
  where
  by : (k : Nat) (d : Bool) → as-fetching (along-if answer d (repeated k (suc n)) s) ≡ fetch-if answer d k (suc n) s
  by k       false = refl
  by zero    true  = refl
  by (suc k) true  = checked (verdict (next-question s (suc n)) h)
    where
    h = answer (next-question s (suc n))
    checked : (v : Maybe Refusal) → as-fetching (along-with answer v n (repeated k (suc n)) s h) ≡ fetch-with answer v k n s h
    checked (just _) = refl
    checked nothing  = cong (rows-of h then_) (one-length answer k n (further s (suc n) h))
