{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31O, the theorems, for every equation, fuel, start, and all lengths.
--
--   `one-slice`      if every page of a sequence passes, then together they are the page that one longer
--                    request would give, with its label, rows, next number and both flags;
--   `right-until`    the rows that were given out before a page is refused are right, too;
--   `honest-passes`  every sequence of right pages passes, and gives that page;
--   `no-pages`       the empty sequence is the page of length 0 that it began with;
--   `moves-on`       if there is a further row, a page of positive length has a greater next number;
--   `stands-still`   a page of length 0 has the same next number and flags;
--   `few-pages`      whoever answers, `fetch` takes at most as many pages as there are rows left;
--   `comes-to-end`   and with right answers and that many pages allowed it gets them all;
--   `all-of-them`    when it says that there are no more rows, whoever answered, all were given out.
module CA31O.Right where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (Status ; Outcome ; answers ; status ; _≤_ ; ≤-refl)
open import CA13D.Arithmetic using (+-assoc ; +-zero)
open import CA13D.Draws using (request)
open import CA13D.General using (size)
open import CA19J.Runs using (≤-trans)
open import CA25M.Updates using (skip)
open import CA29O.Page
open import CA29O.Right using (module Pages)
open import CA30O.Join
open import CA30O.Right using (pages-join ; nothing-wanted)
open import CA31O.Sequence
open import Agda.Builtin.Nat using (_==_)

private
  variable
    A : Set

  ++-assoc : (us vs ws : List A) → (us ++ vs) ++ ws ≡ us ++ (vs ++ ws)
  ++-assoc []       vs ws = refl
  ++-assoc (u ∷ us) vs ws = cong (u ∷_) (++-assoc us vs ws)

  ++-[] : (vs : List A) → vs ++ [] ≡ vs
  ++-[] []       = refl
  ++-[] (v ∷ vs) = cong (v ∷_) (++-[] vs)

  skip-more : (i j : Nat) (vs : List A) → skip j (skip i vs) ≡ skip (i + j) vs
  skip-more zero    j       vs       = refl
  skip-more (suc i) zero    []       = refl
  skip-more (suc i) (suc j) []       = refl
  skip-more (suc i) j       (v ∷ vs) = skip-more i j vs

  take-rest : (n : Nat) (vs : List A) → vs ≡ take n vs ++ skip (size (take n vs)) vs
  take-rest zero    vs       = refl
  take-rest (suc n) []       = refl
  take-rest (suc n) (v ∷ vs) = cong (v ∷_) (take-rest n vs)

  none-after : (vs : List A) → any vs ≡ false → vs ≡ []
  none-after []       h = refl
  none-after (v ∷ vs) ()

  one-more : (a b : Nat) → a ≤ b → a ≤ suc b
  one-more zero    b       l = tt
  one-more (suc a) (suc b) l = one-more a b l

  skip-size : (i : Nat) (vs : List A) → size (skip i vs) ≤ size vs
  skip-size zero    vs       = ≤-refl (size vs)
  skip-size (suc i) []       = tt
  skip-size (suc i) (v ∷ vs) = one-more (size (skip i vs)) (size vs) (skip-size i vs)

  -- A page of positive length takes something, if there is anything.
  takes-some : (k : Nat) (vs : List A) → any vs ≡ true → (1 ≤ size (take (suc k) vs)) × (suc (size (skip (size (take (suc k) vs)) vs)) ≤ size vs)
  takes-some k []       ()
  takes-some k (v ∷ vs) h = tt , skip-size (size (take k vs)) vs

  further-on : (n i : Nat) → 1 ≤ i → suc n ≤ n + i
  further-on zero    (suc i) l = tt
  further-on (suc n) i       l = further-on n i l

------------------------------------------------------------------------
-- One more page, over CA30O's join

private
  -- What is kept beside the rows is what the longer page says.
  joins-to : (g : Page) (n : Nat) (ws : List Row) (next′ : Nat) (more′ : Bool) (end′ : Status) (l : Page) → let h = page (after g n) ws next′ more′ end′ in
             join g h ≡ joined-as l → with-rows (further (without-rows g) n h) (rows-of g ++ ws) ≡ l
  joins-to g@(page q@(asks p t b c f s m) vs next more end) n ws next′ more′ end′ l e with same-query q (asks p t b c f next n) | next == next
  ... | true  | true  = cong the-page e
    where
    the-page : Joined → Page
    the-page (joined-as l) = l
    the-page _             = l
  joins-to (page (asks p t b c f s m) vs next more end) n ws next′ more′ end′ l () | true  | false
  joins-to (page (asks p t b c f s m) vs next more end) n ws next′ more′ end′ l () | false | _

  rows-with : (s : So-far) (vs : List Row) → rows-of (with-rows s vs) ≡ vs
  rows-with (so-far _ _ _ _) vs = refl

  so-far-with : (s : So-far) (vs : List Row) → without-rows (with-rows s vs) ≡ s
  so-far-with (so-far _ _ _ _) vs = refl

total : List (Nat × Page) → Nat
total []             = 0
total ((n , _) ∷ hs) = n + total hs

sum : List Nat → Nat
sum []       = 0
sum (n ∷ ns) = n + sum ns

module Slices (p t b c fuel : Nat) (o : Outcome Row) (start : Nat) where

  slice : Nat → Page
  slice m = cut-out (asks p t b c fuel start m) o

  -- What pages with m rows in all say together
  said : Nat → So-far
  said m = without-rows (slice m)

  rows-to : Nat → List Row
  rows-to m = rows-of (slice m)

  next-to : Nat → Nat
  next-to m = start + size (rows-to m)

  right-page : So-far → Nat → Page
  right-page s n = cut-out (next-question s n) o

  one-further : (m n : Nat) → with-rows (further (said m) n (right-page (said m) n)) (rows-to m ++ rows-of (right-page (said m) n)) ≡ slice (m + n)
  one-further m n = joins-to (slice m) n _ _ _ _ (slice (m + n)) (pages-join p t b c fuel o start m n)

  said-further : (m n : Nat) → further (said m) n (right-page (said m) n) ≡ said (m + n)
  said-further m n = trans (sym (so-far-with _ (rows-to m ++ rows-of (right-page (said m) n)))) (cong without-rows (one-further m n))

  rows-further : (m n : Nat) → rows-to m ++ rows-of (right-page (said m) n) ≡ rows-to (m + n)
  rows-further m n = trans (sym (rows-with (further (said m) n (right-page (said m) n)) _)) (cong rows-of (one-further m n))

  --------------------------------------------------------------------
  -- Progress

  more-after : Nat → Bool
  more-after m = any (skip (next-to m) (answers o))

  -- The rows that are left
  left : Nat → List Row
  left m = skip (next-to m) (answers o)

  -- With a further row, a page of positive length gets somewhere.
  moves-on : (m k : Nat) → more-after m ≡ true → suc (next-to m) ≤ next-to (m + suc k)
  moves-on m k h = subst (suc (next-to m) ≤_) (cong next-in (said-further m (suc k))) (further-on (next-to m) (size (take (suc k) (left m))) (fst (takes-some k (left m) h)))
    where
    next-in : So-far → Nat
    next-in (so-far _ next _ _) = next

  -- And one of length 0 doesn't. All that it says of what follows is as before.
  stands-still : (m : Nat) → right-page (said m) 0 ≡ page (next-question (said m) 0) [] (next-to m) (more-after m) (status o)
  stands-still m = nothing-wanted p t b c fuel o start m

  fewer-left : (m k : Nat) → more-after m ≡ true → suc (size (left (m + suc k))) ≤ size (left m)
  fewer-left m k h = subst (λ vs → suc (size vs) ≤ size (left m)) (trans (skip-more (next-to m) (size (take (suc k) (left m))) (answers o)) (cong (λ i → skip i (answers o)) (cong next-in (said-further m (suc k))))) (snd (takes-some k (left m) h))
    where
    next-in : So-far → Nat
    next-in (so-far _ next _ _) = next

  -- When nothing is left, the pages have had every row.
  all-rows : (m : Nat) → more-after m ≡ false → rows-to m ≡ skip start (answers o)
  all-rows m h = trans (sym (++-[] (rows-to m))) (trans (cong (rows-to m ++_) (sym (none-after (left m) h)))
    (sym (trans (take-rest m (skip start (answers o))) (cong (rows-to m ++_) (skip-more start (size (rows-to m)) (answers o))))))

------------------------------------------------------------------------
-- Pages that are checked

module Sequences (p t b c fuel : Nat) (o : Outcome Row) (is : o ≡ request (suc p) t b c fuel) (start : Nat) where
  open Slices p t b c fuel o start public
  open Pages p t b c fuel o is

  private
    -- A page that passes is the right one.
    is-right : (m n : Nat) (h : Page) → verdict (next-question (said m) n) h ≡ nothing → h ≡ right-page (said m) n
    is-right m n h = accepted-page (next-to m) n h

    passes : (m n : Nat) → verdict (next-question (said m) n) (right-page (said m) n) ≡ nothing
    passes m n = page-accepted (next-to m) n

    goes-to : (m n : Nat) (h : Page) → verdict (next-question (said m) n) h ≡ nothing → (further (said m) n h ≡ said (m + n)) × (rows-to m ++ rows-of h ≡ rows-to (m + n))
    goes-to m n h e = trans (cong (further (said m) n) (is-right m n h e)) (said-further m n) , trans (cong (λ h → rows-to m ++ rows-of h) (is-right m n h e)) (rows-further m n)

  --------------------------------------------------------------------
  -- A given sequence

  -- Of a reading that begins after pages with m rows
  Good : Nat → Nat → Maybe (List Row × So-far) → Set
  Good m k nothing         = ⊤
  Good m k (just (vs , s)) = (s ≡ said (m + k)) × (rows-to m ++ vs ≡ rows-to (m + k))

  private
    before : (m n k : Nat) (vs : List Row) (r : Maybe (List Row × So-far)) → rows-to m ++ vs ≡ rows-to (m + n) → Good (m + n) k r → Good m (n + k) (behind vs r)
    before m n k vs nothing         e g       = tt
    before m n k vs (just (ws , s)) e (i , j) = trans i (cong said (+-assoc m n k)) , trans (sym (++-assoc (rows-to m) vs ws)) (trans (cong (_++ ws) e) (trans j (cong rows-to (+-assoc m n k))))

  reads-right : (m : Nat) (hs : List (Nat × Page)) → Good m (total hs) (collected (read (said m) hs))
  reads-right m []             = cong said (sym (+-zero m)) , trans (++-[] (rows-to m)) (cong rows-to (sym (+-zero m)))
  reads-right m ((n , h) ∷ hs) = by (verdict (next-question (said m) n) h) refl
    where
    by : (v : Maybe Refusal) → verdict (next-question (said m) n) h ≡ v → Good m (n + total hs) (collected (read-with v (said m) n h hs))
    by (just _) e = tt
    by nothing  e = before m n (total hs) (rows-of h) (collected (read (further (said m) n h) hs)) (snd (goes-to m n h e))
      (subst (λ s → Good (m + n) (total hs) (collected (read s hs))) (sym (fst (goes-to m n h e))) (reads-right (m + n) hs))

  -- All rows that are given out, also if a later page is refused
  given-out : Reading → List Row
  given-out (vs then r) = vs ++ given-out r
  given-out (ends _)    = []
  given-out (wrong _)   = []

  right-until : (m : Nat) (hs : List (Nat × Page)) → Σ Nat λ k → rows-to m ++ given-out (read (said m) hs) ≡ rows-to (m + k)
  right-until m []             = 0 , trans (++-[] (rows-to m)) (cong rows-to (sym (+-zero m)))
  right-until m ((n , h) ∷ hs) = by (verdict (next-question (said m) n) h) refl
    where
    by : (v : Maybe Refusal) → verdict (next-question (said m) n) h ≡ v → Σ Nat λ k → rows-to m ++ given-out (read-with v (said m) n h hs) ≡ rows-to (m + k)
    by (just _) e = 0 , trans (++-[] (rows-to m)) (cong rows-to (sym (+-zero m)))
    by nothing  e = n + fst rest , trans (sym (++-assoc (rows-to m) (rows-of h) _)) (trans (cong (_++ given-out (read (further (said m) n h) hs)) (snd (goes-to m n h e))) (trans (snd rest) (cong rows-to (+-assoc m n (fst rest)))))
      where
      rest : Σ Nat λ k → rows-to (m + n) ++ given-out (read (further (said m) n h) hs) ≡ rows-to ((m + n) + k)
      rest = subst (λ s → Σ Nat λ k → rows-to (m + n) ++ given-out (read s hs) ≡ rows-to ((m + n) + k)) (sym (fst (goes-to m n h e))) (right-until (m + n) hs)

  private
    whole-page : (r : Reading) (k : Nat) → Good 0 k (collected r) → (l : Page) → in-one r ≡ just l → l ≡ slice k
    whole-page r k g l = at (collected r) g
      where
      at : (x : Maybe (List Row × So-far)) → Good 0 k x → page-in x ≡ just l → l ≡ slice k
      at (just (vs , s)) (i , j) e = trans (sym (the-page e)) (trans (cong (λ s → with-rows s vs) i) (cong (with-rows (said k)) j))
        where
        the-page : {g h : Page} → just g ≡ just h → g ≡ h
        the-page {g} e = cong (λ { (just g) → g ; nothing → g }) e
      at nothing _ ()

  -- Whatever pages came: if all passed, they are the page of so many rows, from the same start.
  one-slice : (g : Page) (hs : List (Nat × Page)) (r : Reading) (l : Page) → from-start p t b c fuel start g hs ≡ opened r → in-one r ≡ just l → l ≡ slice (total hs)
  one-slice g hs r l e i = by (verdict (asks p t b c fuel start 0) g) refl e
    where
    the-reading : Opened → Reading
    the-reading (opened r)     = r
    the-reading (not-opened _) = r
    by : (v : Maybe Refusal) → verdict (asks p t b c fuel start 0) g ≡ v → opened-if v g hs ≡ opened r → l ≡ slice (total hs)
    by nothing  e j = whole-page r (total hs) (subst (λ r → Good 0 (total hs) (collected r)) (trans (cong (λ g → read (without-rows g) hs) (sym (accepted-page start 0 g e))) (cong the-reading j)) (reads-right 0 hs)) l i
    by (just _) e ()

  -- The empty sequence is the page that it began with, and so it has the right next number and flags.
  no-pages : (g : Page) → verdict (asks p t b c fuel start 0) g ≡ nothing → (from-start p t b c fuel start g [] ≡ opened (ends (said 0))) × (in-one (ends (said 0)) ≡ just (slice 0))
  no-pages g e = trans (cong (λ v → opened-if v g []) e) (cong (λ g → opened (ends (without-rows g))) (accepted-page start 0 g e)) , refl

  -- Right pages of these lengths, each for the question that the ones before it lead to
  in-turn : So-far → List Nat → List (Nat × Page)
  in-turn s []       = []
  in-turn s (n ∷ ns) = (n , right-page s n) ∷ in-turn (further s n (right-page s n)) ns

  honest-reads : (m : Nat) (ns : List Nat) → Σ (List Row) λ vs → collected (read (said m) (in-turn (said m) ns)) ≡ just (vs , said (m + sum ns))
  honest-reads m []       = [] , cong (λ m → just ([] , said m)) (sym (+-zero m))
  honest-reads m (n ∷ ns) = rows-of h ++ fst rest , trans (cong (λ v → collected (read-with v (said m) n h (in-turn (further (said m) n h) ns))) (passes m n)) (trans (cong (behind (rows-of h)) (snd rest)) (cong (λ m → just (rows-of h ++ fst rest , said m)) (+-assoc m n (sum ns))))
    where
    h = right-page (said m) n
    rest : Σ (List Row) λ vs → collected (read (further (said m) n h) (in-turn (further (said m) n h) ns)) ≡ just (vs , said ((m + n) + sum ns))
    rest = subst (λ s → Σ (List Row) λ vs → collected (read s (in-turn s ns)) ≡ just (vs , said ((m + n) + sum ns))) (sym (said-further m n)) (honest-reads (m + n) ns)

  -- Every way to cut a page into pages gives it back.
  honest-passes : (ns : List Nat) → Σ Reading λ r → (from-start p t b c fuel start (slice 0) (in-turn (said 0) ns) ≡ opened r) × (in-one r ≡ just (slice (sum ns)))
  honest-passes ns = r , (cong (λ v → opened-if v (slice 0) hs) (page-accepted start 0) , by (snd (honest-reads 0 ns)) (reads-right 0 hs))
    where
    hs = in-turn (said 0) ns
    r  = read (said 0) hs
    totals : (s : So-far) (ns : List Nat) → total (in-turn s ns) ≡ sum ns
    totals s []       = refl
    totals s (n ∷ ns) = cong (n +_) (totals (further s n (right-page s n)) ns)
    by : collected r ≡ just (fst (honest-reads 0 ns) , said (sum ns)) → Good 0 (total hs) (collected r) → in-one r ≡ just (slice (sum ns))
    by e g = trans (cong page-in e) (at (subst (Good 0 (total hs)) e g))
      where
      at : Good 0 (total hs) (just (fst (honest-reads 0 ns) , said (sum ns))) → just (with-rows (said (sum ns)) (fst (honest-reads 0 ns))) ≡ just (slice (sum ns))
      at (_ , j) = cong (λ vs → just (with-rows (said (sum ns)) vs)) (trans j (cong rows-to (totals (said 0) ns)))

  --------------------------------------------------------------------
  -- As long as there are rows, whoever answers

  asked : Fetching → Nat
  asked (_ then f)         = suc (asked f)
  asked (no-more-rows _)   = 0
  asked (more-rows _)      = 0
  asked (standing-still _) = 0
  asked (wrong _)          = 0

  private
    -- One page that passes, and what follows it
    on : (k m : Nat) (h : Page) → verdict (next-question (said m) (suc k)) h ≡ nothing → further (said m) (suc k) h ≡ said (m + suc k)
    on k m h e = fst (goes-to m (suc k) h e)

  few-pages : (answer : Question → Page) (pages grant m : Nat) → asked (fetch answer pages grant (said m)) ≤ size (left m)
  few-pages answer pages grant m = by pages grant (more-after m) refl
    where
    by : (pages grant : Nat) (d : Bool) → more-after m ≡ d → asked (fetch-if answer d pages grant (said m)) ≤ size (left m)
    by pages       grant   false e = tt
    by pages       zero    true  e = tt
    by zero        (suc k) true  e = tt
    by (suc pages) (suc k) true  e = checked (verdict (next-question (said m) (suc k)) h) refl
      where
      h = answer (next-question (said m) (suc k))
      checked : (v : Maybe Refusal) → verdict (next-question (said m) (suc k)) h ≡ v → asked (fetch-with answer v pages k (said m) h) ≤ size (left m)
      checked (just _) i = tt
      checked nothing  i = ≤-trans (suc (asked (fetch answer pages (suc k) (further (said m) (suc k) h)))) (suc (size (left (m + suc k)))) (size (left m))
        (subst (λ s → asked (fetch answer pages (suc k) s) ≤ size (left (m + suc k))) (sym (on k m h i)) (few-pages answer pages (suc k) (m + suc k))) (fewer-left m k e)

  -- What was given out, and what was said at the end, if that is that nothing is left
  finished : Fetching → Maybe (List Row × So-far)
  finished (vs then f)        = behind vs (finished f)
  finished (no-more-rows s)   = just ([] , s)
  finished (more-rows _)      = nothing
  finished (standing-still _) = nothing
  finished (wrong _)          = nothing

  All-after : Nat → Maybe (List Row × So-far) → Set
  All-after m nothing         = ⊤
  All-after m (just (vs , s)) = (rows-to m ++ vs ≡ skip start (answers o)) × (Σ Nat λ k → (s ≡ said k) × (more-after k ≡ false))

  all-of-them : (answer : Question → Page) (pages grant m : Nat) → All-after m (finished (fetch answer pages grant (said m)))
  all-of-them answer pages grant m = by pages grant (more-after m) refl
    where
    by : (pages grant : Nat) (d : Bool) → more-after m ≡ d → All-after m (finished (fetch-if answer d pages grant (said m)))
    by pages       grant   false e = trans (++-[] (rows-to m)) (all-rows m e) , (m , (refl , e))
    by pages       zero    true  e = tt
    by zero        (suc k) true  e = tt
    by (suc pages) (suc k) true  e = checked (verdict (next-question (said m) (suc k)) h) refl
      where
      h = answer (next-question (said m) (suc k))
      behind-it : (x : Maybe (List Row × So-far)) → rows-to m ++ rows-of h ≡ rows-to (m + suc k) → All-after (m + suc k) x → All-after m (behind (rows-of h) x)
      behind-it nothing         i a       = tt
      behind-it (just (vs , s)) i (a , b) = trans (sym (++-assoc (rows-to m) (rows-of h) vs)) (trans (cong (_++ vs) i) a) , b
      checked : (v : Maybe Refusal) → verdict (next-question (said m) (suc k)) h ≡ v → All-after m (finished (fetch-with answer v pages k (said m) h))
      checked (just _) i = tt
      checked nothing  i = behind-it (finished (fetch answer pages (suc k) (further (said m) (suc k) h))) (snd (goes-to m (suc k) h i))
        (subst (λ s → All-after (m + suc k) (finished (fetch answer pages (suc k) s))) (sym (on k m h i)) (all-of-them answer pages (suc k) (m + suc k)))

  -- Right answers, a positive length, and as many pages as rows are left: then nothing is missing.
  honest : Question → Page
  honest q = cut-out q o

  comes-to-end : (pages k m : Nat) → size (left m) ≤ pages → Σ (List Row × So-far) λ x → finished (fetch honest pages (suc k) (said m)) ≡ just x
  comes-to-end pages k m l = by pages l (more-after m) refl
    where
    by : (pages : Nat) → size (left m) ≤ pages → (d : Bool) → more-after m ≡ d → Σ (List Row × So-far) λ x → finished (fetch-if honest d pages (suc k) (said m)) ≡ just x
    by pages       l false e = ([] , said m) , refl
    by zero        l true  e = ⊥-elim (≤-trans (suc (size (left (m + suc k)))) (size (left m)) 0 (fewer-left m k e) l)
    by (suc pages) l true  e = _ , trans (cong (λ v → finished (fetch-with honest v pages k (said m) h)) (passes m (suc k))) (cong (behind (rows-of h)) (snd rest))
      where
      h = right-page (said m) (suc k)
      rest : Σ (List Row × So-far) λ x → finished (fetch honest pages (suc k) (further (said m) (suc k) h)) ≡ just x
      rest = subst (λ s → Σ (List Row × So-far) λ x → finished (fetch honest pages (suc k) s) ≡ just x) (sym (said-further m (suc k)))
        (comes-to-end pages k (m + suc k) (≤-trans (suc (size (left (m + suc k)))) (size (left m)) (suc pages) (fewer-left m k e) l))
