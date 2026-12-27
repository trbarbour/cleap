{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30O, the theorems. Two adjacent pages are one longer page, with its label, its rows,
-- its next number and both its flags. This holds for every start and both lengths, also if a
-- length is 0, if the start is past the end, or if the search was cut and no row is left.
module CA30O.Right where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (Status ; Outcome ; answers ; status)
open import CA13D.Arithmetic using (+-assoc ; +-zero)
open import CA13D.Draws using (request)
open import CA13D.General using (size)
open import CA25M.Updates using (skip)
open import CA29O.Page
open import CA29O.Right using (joined ; module Pages)
open import CA30O.Join
open import Agda.Builtin.Nat using (_==_)

private
  variable
    A : Set

  size-++ : (vs ws : List A) → size (vs ++ ws) ≡ size vs + size ws
  size-++ []       ws = refl
  size-++ (v ∷ vs) ws = cong suc (size-++ vs ws)

  skip-more : (i j : Nat) (vs : List A) → skip j (skip i vs) ≡ skip (i + j) vs
  skip-more zero    j       vs       = refl
  skip-more (suc i) zero    []       = refl
  skip-more (suc i) (suc j) []       = refl
  skip-more (suc i) j       (v ∷ vs) = skip-more i j vs

  same-self : (n : Nat) → (n == n) ≡ true
  same-self zero    = refl
  same-self (suc n) = same-self n

  same-to : (m n : Nat) → (m == n) ≡ true → m ≡ n
  same-to zero    zero    h = refl
  same-to zero    (suc n) ()
  same-to (suc m) zero    ()
  same-to (suc m) (suc n) h = cong suc (same-to m n h)

  and : {d e : Bool} → d ≡ true → e ≡ true → (d && e) ≡ true
  and refl h = h

  both-true : (d e : Bool) → (d && e) ≡ true → (d ≡ true) × (e ≡ true)
  both-true true e h = refl , h

------------------------------------------------------------------------
-- 1. The slices of any list of answers

module _ (p t b c fuel : Nat) (o : Outcome (Nat × Nat)) where

  private
    slice : Nat → Nat → Page
    slice start most = cut-out (asks p t b c fuel start most) o

    same-label : (s m s′ m′ : Nat) → same-query (asks p t b c fuel s m) (asks p t b c fuel s′ m′) ≡ true
    same-label s m s′ m′ = and (same-self p) (and (same-self t) (and (same-self b) (and (same-self c) (same-self fuel))))

    rows-at : Nat → Nat → List (Nat × Nat)
    rows-at start most = take most (skip start (answers o))

    next-of : Nat → Nat → Nat
    next-of start most = start + size (rows-at start most)

    all-rows : (start m n : Nat) → rows-at start m ++ rows-at (next-of start m) n ≡ rows-at start (m + n)
    all-rows start m n = trans (cong (λ vs → rows-at start m ++ take n vs) (sym (skip-more start (size (rows-at start m)) (answers o)))) (joined m n (skip start (answers o)))

    last-next : (start m n : Nat) → next-of (next-of start m) n ≡ next-of start (m + n)
    last-next start m n = trans (+-assoc start (size (rows-at start m)) (size (rows-at (next-of start m) n)))
      (cong (start +_) (trans (sym (size-++ (rows-at start m) (rows-at (next-of start m) n))) (cong size (all-rows start m n))))

  -- The second page starts with the next number of the first one.
  pages-join : (start m n : Nat) → join (slice start m) (cut-out (after (slice start m) n) o) ≡ joined-as (slice start (m + n))
  pages-join start m n = trans (labels (same-label start m (next-of start m) n) (same-self (next-of start m)))
    (cong joined-as (trans (cong (λ vs → page (asks p t b c fuel start (m + n)) vs (next-of (next-of start m) n) (any (skip (next-of (next-of start m) n) (answers o))) (status o)) (all-rows start m n))
                           (cong (λ k → page (asks p t b c fuel start (m + n)) (rows-at start (m + n)) k (any (skip k (answers o))) (status o)) (last-next start m n))))
    where
    second = cut-out (after (slice start m) n) o
    labels : same-query (asks p t b c fuel start m) (asks p t b c fuel (next-of start m) n) ≡ true → (next-of start m == next-of start m) ≡ true
           → join (slice start m) second ≡ joined-as (page (asks p t b c fuel start (m + n)) (rows-at start m ++ rows-at (next-of start m) n) (next-of (next-of start m) n)
                                                     (any (skip (next-of (next-of start m) n) (answers o))) (status o))
    labels e f with same-query (asks p t b c fuel start m) (asks p t b c fuel (next-of start m) n) | next-of start m == next-of start m
    ... | true | true = refl
    labels e () | true | false
    labels () f | false | _

  ----------------------------------------------------------------------
  -- 2. The flags

  -- A second page without rows says of what follows the same as the first one.
  nothing-wanted : (start m : Nat) → cut-out (after (slice start m) 0) o ≡ page (after (slice start m) 0) [] (next-of start m) (any (skip (next-of start m) (answers o))) (status o)
  nothing-wanted start m = cong (λ k → page (after (slice start m) 0) [] k (any (skip k (answers o))) (status o)) (+-zero (next-of start m))

  -- After a page that nothing follows, each further page is empty, and nothing follows it. That
  -- holds whether the search has ended or was cut.
  nothing-follows : (start m n : Nat) → any (skip (next-of start m) (answers o)) ≡ false
                  → cut-out (after (slice start m) n) o ≡ page (after (slice start m) n) [] (next-of start m) false (status o)
  nothing-follows start m n h = trans (cong (λ vs → page (after (slice start m) n) vs (k + size vs) (any (skip (k + size vs) (answers o))) (status o)) (none n (skip k (answers o)) h))
    (trans (cong (λ i → page (after (slice start m) n) [] i (any (skip i (answers o))) (status o)) (+-zero k)) (cong (λ d → page (after (slice start m) n) [] k d (status o)) h))
    where
    k = next-of start m
    none : (n : Nat) (vs : List (Nat × Nat)) → any vs ≡ false → take n vs ≡ []
    none zero    vs       h = refl
    none (suc n) []       h = refl
    none (suc n) (v ∷ vs) ()

------------------------------------------------------------------------
-- 3. What is joined at all: the same query, and the row that comes next

query-of : Question → Nat × (Nat × (Nat × (Nat × Nat)))
query-of (asks p t b c fuel _ _) = p , t , b , c , fuel

label next-row : Page → Nat
label (page (asks _ _ _ _ _ start _) _ _ _ _) = start
next-row (page _ _ next _ _) = next

about : Page → Question
about (page q _ _ _ _) = q

only-adjacent : (g h l : Page) → join g h ≡ joined-as l → (query-of (about g) ≡ query-of (about h)) × (label h ≡ next-row g)
only-adjacent (page q@(asks p t b c f s m) vs next x e) (page r@(asks p′ t′ b′ c′ f′ s′ m′) ws next′ x′ e′) l h =
  by (same-query q r) (s′ == next) refl refl h
  where
  by : (d a : Bool) → same-query q r ≡ d → (s′ == next) ≡ a → join (page q vs next x e) (page r ws next′ x′ e′) ≡ joined-as l → (query-of q ≡ query-of r) × (s′ ≡ next)
  by true  true  u v _ =
    let p= , h₁ = both-true (p == p′) _ u
        t= , h₂ = both-true (t == t′) _ h₁
        b= , h₃ = both-true (b == b′) _ h₂
        c= , f= = both-true (c == c′) _ h₃
    in trans (cong (λ p → p , t , b , c , f) (same-to p p′ p=)) (trans (cong (λ t → p′ , t , b , c , f) (same-to t t′ t=)) (trans (cong (λ b → p′ , t′ , b , c , f) (same-to b b′ b=))
         (trans (cong (λ c → p′ , t′ , b′ , c , f) (same-to c c′ c=)) (cong (λ f → p′ , t′ , b′ , c′ , f) (same-to f f′ f=))))) , same-to s′ next v
  by true  false u v h with same-query q r | s′ == next
  by true  false u  () h  | _     | true
  by true  false () v  h  | false | _
  by true  false u  v  () | true  | false
  by false a     u v h with same-query q r
  by false a     () v h  | true
  by false a     u  v () | false

------------------------------------------------------------------------
-- 4. Two pages that are accepted

module TwoPages (p t b c fuel : Nat) (o : Outcome (Nat × Nat)) (is : o ≡ request (suc p) t b c fuel) (start m n : Nat) where
  open Pages p t b c fuel o is

  private
    asked : Question
    asked = asks p t b c fuel start m

  -- Each was accepted for its own question. Then they are put together, the longer page is the
  -- slice, and it would be accepted as well.
  accepted-join : (g h : Page) → verdict asked g ≡ nothing → verdict (after g n) h ≡ nothing → join g h ≡ joined-as (cut-out (both asked n) o)
  accepted-join g h u v = subst (λ g → verdict (after g n) h ≡ nothing → join g h ≡ joined-as (cut-out (both asked n) o)) (sym (accepted-page start m g u))
    (λ v → trans (cong (join (cut-out asked o)) (accepted-page _ n h v)) (pages-join p t b c fuel o start m n)) v

  longer-accepted : verdict (both asked n) (cut-out (both asked n) o) ≡ nothing
  longer-accepted = page-accepted start (m + n)

  private
    first-page = cut-out asked o
    second-page = cut-out (after first-page n) o
    longer = cut-out (both asked n) o

  -- Both ways take the right pages, with the same result.
  one-by-one-right : one-by-one asked n first-page second-page ≡ right longer
  one-by-one-right = trans (cong (λ v → one-by-one-with v (verdict (after first-page n) second-page) (join first-page second-page)) (page-accepted start m))
    (trans (cong (λ v → one-by-one-with nothing v (join first-page second-page)) (page-accepted _ n)) (cong (one-by-one-with nothing nothing) (pages-join p t b c fuel o start m n)))

  all-at-once-right : all-at-once asked n first-page second-page ≡ right longer
  all-at-once-right = trans (cong (all-at-once-with (both asked n)) (pages-join p t b c fuel o start m n)) (cong (whole-with longer) longer-accepted)

  -- What either way gives out is the slice.
  one-by-one-slice : (g h l : Page) → one-by-one asked n g h ≡ right l → l ≡ longer
  one-by-one-slice g h l e = by (verdict asked g) (verdict (after g n) h) (join g h) refl refl refl e
    where
    by : (u v : Maybe Refusal) (j : Joined) → verdict asked g ≡ u → verdict (after g n) h ≡ v → join g h ≡ j → one-by-one-with u v j ≡ right l → l ≡ longer
    by nothing nothing (joined-as l′) u v j e = trans (sym (the-page e)) (the-joined (trans (sym j) (accepted-join g h u v)))
      where
      the-page : {g h : Page} → right g ≡ right h → g ≡ h
      the-page {g} e = cong (λ { (right g) → g ; _ → g }) e
      the-joined : {g h : Page} → joined-as g ≡ joined-as h → g ≡ h
      the-joined {g} e = cong (λ { (joined-as g) → g ; _ → g }) e
    by (just _) _        _           _ _ _ ()
    by nothing  (just _) _           _ _ _ ()
    by nothing  nothing  other-query _ _ _ ()
    by nothing  nothing  not-next    _ _ _ ()

  all-at-once-slice : (g h l : Page) → all-at-once asked n g h ≡ right l → l ≡ longer
  all-at-once-slice g h l = by (join g h)
    where
    whole : (l′ : Page) (v : Maybe Refusal) → verdict (both asked n) l′ ≡ v → whole-with l′ v ≡ right l → l ≡ longer
    whole l′ nothing  v e = trans (sym (cong (λ { (right g) → g ; _ → l′ }) e)) (accepted-page start (m + n) l′ v)
    whole l′ (just _) v ()
    by : (j : Joined) → all-at-once-with (both asked n) j ≡ right l → l ≡ longer
    by (joined-as l′) e = whole l′ (verdict (both asked n) l′) refl e
    by other-query ()
    by not-next    ()

  -- Two pages that pass one by one also pass at once. The reverse fails (Controls.other-split).
  one-by-one-passes : (g h l : Page) → one-by-one asked n g h ≡ right l → all-at-once asked n g h ≡ right longer
  one-by-one-passes g h l e = by (verdict asked g) (verdict (after g n) h) (join g h) refl refl e
    where
    by : (u v : Maybe Refusal) (j : Joined) → verdict asked g ≡ u → verdict (after g n) h ≡ v → one-by-one-with u v j ≡ right l → all-at-once asked n g h ≡ right longer
    by nothing  nothing  _ u v _ = trans (cong (all-at-once-with (both asked n)) (accepted-join g h u v)) (cong (whole-with longer) longer-accepted)
    by (just _) _        _ _ _ ()
    by nothing  (just _) _ _ _ ()
