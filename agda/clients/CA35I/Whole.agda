{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35I, a search in two processes and one that never stops, for any `Queries`. The first
-- process shows some pages and stores its text. The second one opens it, makes the transitions
-- again in any calls, and shows more pages. Then:
--
--   `in-two`       the rows of both replies, one after the other, are those of one search that is
--                  asked for all the pages, and the last status shown is its status. The premise
--                  about the calls is the number that the first reply shows;
--   `nothing-lost` if that status is `exhausted`, each row is there as often as in any complete
--                  search of the same tree. So no row is lost, and none comes twice for the stop.
--
-- Saved.RepliesRight.resumed compares two replies. Here they are compared with the search.
module CA35I.Whole where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import CA11J.Rounds hiding (resumed)
open import CA11J.RoundsStores using (Keeping; SessionIn)
open import CA11J.RoundsCertified using (Left; accounted; nothing-left)
open import CA21A.Counting using (reply-in; more-counted-in)
open import CA22B.Text using (Symbol)
open import CA22M.Client hiding (whole)
open import CA22M.Exact using (sum; calls; countdown; expected; as-read; after-all) renaming (told to left-or-there)
open import Saved.Header using (as-stored; within)
open import Saved.Opening
open import Saved.OpeningRight
open import Saved.Replies hiding (refused)
open import Saved.RepliesRight

private variable
  A : Set

pages : List Request → List Event
pages []       = []
pages (r ∷ rs) = page r ∷ pages rs

------------------------------------------------------------------------
-- What some lines say: the rows, the last status and the last number

rows : List (Shown A) → List A
rows []                     = []
rows (answered vs _ _ ∷ os) = vs ++ rows os
rows (there ∷ os)           = rows os
rows (missing _ ∷ os)       = rows os
rows (no-such-number ∷ os)  = rows os

last-status : Status → List (Shown A) → Status
last-status w []                    = w
last-status _ (answered _ _ w ∷ os) = last-status w os
last-status w (there ∷ os)          = last-status w os
last-status w (missing _ ∷ os)      = last-status w os
last-status w (no-such-number ∷ os) = last-status w os

last-number : Nat → List (Shown A) → Nat
last-number T []                    = T
last-number _ (answered _ T _ ∷ os) = last-number T os
last-number T (there ∷ os)          = last-number T os
last-number T (missing _ ∷ os)      = last-number T os
last-number T (no-such-number ∷ os) = last-number T os

module _ {Q : Queries} where
  open Queries Q

  -- The lines of a reply, and the text at its end
  lines-of : Told Q → List (Shown Answer)
  lines-of (ends-with _) = []
  lines-of (o then t)    = o ∷ lines-of t

  end-of : Told Q → Maybe (List Symbol)
  end-of (ends-with s) = s
  end-of (_ then t)    = end-of t

  lines-in : Reply Q → List (Shown Answer)
  lines-in (told t) = lines-of t
  lines-in _        = []

  text-in : Reply Q → Maybe (List Symbol)
  text-in (told t) = end-of t
  text-in _        = nothing

------------------------------------------------------------------------
-- Pages in a row

private
  ++-again : (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
  ++-again []       ys zs = refl
  ++-again (x ∷ xs) ys zs = cong (x ∷_) (++-again xs ys zs)

  more-rows : (os os′ : List (Shown A)) → rows (os ++ os′) ≡ rows os ++ rows os′
  more-rows []                     os′ = refl
  more-rows (answered vs _ _ ∷ os) os′ = trans (cong (vs ++_) (more-rows os os′)) (sym (++-again vs (rows os) (rows os′)))
  more-rows (there ∷ os)           os′ = more-rows os os′
  more-rows (missing _ ∷ os)       os′ = more-rows os os′
  more-rows (no-such-number ∷ os)  os′ = more-rows os os′

  later-status : (w : Status) (os os′ : List (Shown A)) → last-status w (os ++ os′) ≡ last-status (last-status w os) os′
  later-status w []                    os′ = refl
  later-status _ (answered _ _ w ∷ os) os′ = later-status w os os′
  later-status w (there ∷ os)          os′ = later-status w os os′
  later-status w (missing _ ∷ os)      os′ = later-status w os os′
  later-status w (no-such-number ∷ os) os′ = later-status w os os′

  -- The replies to calls have no rows and no status.
  no-rows : (ws : List Nat) (R : Nat) → rows {A} (countdown left-or-there ws R) ≡ []
  no-rows []       R = refl
  no-rows {A} (w ∷ ws) R = by (R - w)
    where
    open import Agda.Builtin.Nat using (_-_)
    by : (m : Nat) → rows {A} (left-or-there m ∷ countdown left-or-there ws m) ≡ []
    by zero    = no-rows ws 0
    by (suc m) = no-rows ws (suc m)

  no-status : (w₀ : Status) (ws : List Nat) (R : Nat) → last-status {A} w₀ (countdown left-or-there ws R) ≡ w₀
  no-status w₀ []       R = refl
  no-status {A} w₀ (w ∷ ws) R = by (R - w)
    where
    open import Agda.Builtin.Nat using (_-_)
    by : (m : Nat) → last-status {A} w₀ (left-or-there m ∷ countdown left-or-there ws m) ≡ w₀
    by zero    = no-status w₀ ws 0
    by (suc m) = no-status w₀ ws (suc m)

  pages-after : (rs rs′ : List Request) → pages (rs ++ rs′) ≡ pages rs ++ pages rs′
  pages-after []       rs′ = refl
  pages-after (r ∷ rs) rs′ = cong (page r ∷_) (pages-after rs rs′)

  -- The search on the list that never stops
  its-rows : (rs : List Request) (T : Nat) (y : Session A) → rows (expected (pages rs) 0 T y) ≡ answers (given rs y)
  its-rows []       T y = refl
  its-rows (r ∷ rs) T y = cong (fst (more r y) ++_) (its-rows rs _ (snd (more r y)))

  its-status : (rs : List Request) (T : Nat) (y : Session A) → last-status (state-of y) (expected (pages rs) 0 T y) ≡ status (given rs y)
  its-status []       T y = refl
  its-status (r ∷ rs) T y = its-status rs _ (snd (more r y))

------------------------------------------------------------------------
-- Any queries

module _ (Q : Queries) (q : Queries.Query Q) (first : Nat) where
  open Queries Q

  -- One search of the query's tree, with nothing between it and the client
  whole : List Request → Outcome Answer
  whole rs = given rs (by-rounds first (tree q))

  private
    split : (es es′ : List Event) (r : Running Q q) → shows Q (es ++ es′) r ≡ shows Q es r ++ shows Q es′ (after Q es r)
    split []       es′ (c with-first f) = refl
    split (e ∷ es) es′ (c with-first f) with step tree f q e c
    ... | o then c′ = cong (o ∷_) (split es es′ (c′ with-first f))

    lines-are : (es : List Event) (r : Running Q q) → lines-of (run-on Q es r) ≡ shows Q es r
    lines-are es r = trans (cong lines-of (as-shown Q es r)) (by (shows Q es r))
      where
      by : (os : List (Shown Answer)) {s : Maybe (List Symbol)} → lines-of (lines-then Q os (ends-with s)) ≡ os
      by []       = refl
      by (o ∷ os) = cong (o ∷_) (by os)

    end-is : (es : List Event) (r : Running Q q) → end-of (run-on Q es r) ≡ text-of Q (after Q es r)
    end-is es r = trans (cong end-of (as-shown Q es r)) (by (shows Q es r))
      where
      by : (os : List (Shown Answer)) {s : Maybe (List Symbol)} → end-of (lines-then Q os (ends-with s)) ≡ s
      by []       = refl
      by (_ ∷ os) = by os

    start : Keeping → Running Q q
    start = from-the-start Q q first

    -- One reply to pages from the start
    one-rows : (h : Keeping) (rs : List Request) → rows (shows Q (pages rs) (start h)) ≡ answers (whole rs)
    one-rows h rs = trans (cong rows (as-read tree first q h 0 tt (pages rs))) (its-rows rs 0 (by-rounds first (tree q)))

    one-status : (h : Keeping) (rs : List Request) → last-status cut (shows Q (pages rs) (start h)) ≡ status (whole rs)
    one-status h rs = trans (cong (last-status cut) (as-read tree first q h 0 tt (pages rs))) (its-status rs 0 (by-rounds first (tree q)))

    -- After pages a search is ready, at the number that was shown last.
    Ready-at : Nat → Running Q q → Set
    Ready-at T (c with-first _) = Σ Keeping λ h → Σ (SessionIn h Answer) λ x → c ≡ ready h T x

    still-ready : (rs : List Request) (h : Keeping) (T : Nat) (x : SessionIn h Answer) → Ready-at (last-number T (shows Q {q} (pages rs) (ready h T x with-first first))) (after Q (pages rs) (ready h T x with-first first))
    still-ready []       h T x = h , (x , refl)
    still-ready (r ∷ rs) h T x with more-counted-in h r x
    ... | reply-in vs x′ n = still-ready rs h (T + n) x′

    calls-enough : (r : Running Q q) (T : Nat) → Ready-at T r → (real : Real Q r) (limit : Nat) (text : List Symbol) (e : text-of Q r ≡ just text) (s : within limit text ≡ true)
                 → number-in Q (goes-on Q r real limit text e s) ≡ T
    calls-enough (_ with-first _) T (h , (x , refl)) real limit text e s = refl

  in-one : (h : Keeping) (rs : List Request) → let r = reply Q (begin h first q (pages rs)) in
           (rows (lines-in r) ≡ answers (whole rs)) × (last-status cut (lines-in r) ≡ status (whole rs))
  in-one h rs = trans (cong rows (lines-are (pages rs) (start h))) (one-rows h rs) , trans (cong (last-status cut) (lines-are (pages rs) (start h))) (one-status h rs)

  in-two : (h h′ : Keeping) (rs rs′ : List Request) (limit : Nat) (text : List Symbol) (ws : List Nat)
         → let one = reply Q (begin h first q (pages rs))
               two = reply Q (go-on h′ limit as-stored q text (calls ws ++ pages rs′)) in
           text-in one ≡ just text → within limit text ≡ true → last-number 0 (lines-in one) ≤ sum ws
         → (rows (lines-in one) ++ rows (lines-in two) ≡ answers (whole (rs ++ rs′)))
         × (last-status (last-status cut (lines-in one)) (lines-in two) ≡ status (whole (rs ++ rs′)))
  in-two h h′ rs rs′ limit text ws e s p =
      trans (cong₂ (λ os os′ → rows os ++ rows os′) one-is two-is)
        (trans (cong (rows os₁ ++_) (trans (more-rows (countdown left-or-there ws T) os₂) (cong (_++ rows os₂) (no-rows ws T))))
        (trans (sym (more-rows os₁ os₂)) (trans (cong rows together) (one-rows h (rs ++ rs′)))))
    , trans (cong₂ (λ os os′ → last-status (last-status cut os) os′) one-is two-is)
        (trans (later-status _ (countdown left-or-there ws T) os₂) (trans (cong (λ w → last-status w os₂) (no-status _ ws T))
        (trans (sym (later-status cut os₁ os₂)) (trans (cong (last-status cut) together) (one-status h (rs ++ rs′))))))
    where
    cong₂ : {A B C : Set} (f : A → B → C) {a a′ : A} {b b′ : B} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
    cong₂ f refl refl = refl
    r = after Q (pages rs) (start h)
    os₁ = shows Q (pages rs) (start h)
    os₂ = shows Q (pages rs′) r
    one-is : lines-of (run-on Q (pages rs) (start h)) ≡ os₁
    one-is = lines-are (pages rs) (start h)
    e′ : text-of Q r ≡ just text
    e′ = trans (sym (end-is (pages rs) (start h))) e
    real : Real Q r
    real = real-after Q (pages rs) (start h) (real-start Q q first h)
    T = number-in Q (goes-on Q r real limit text e′ s)
    enough : T ≤ sum ws
    enough = subst (_≤ sum ws) (trans (cong (last-number 0) one-is) (sym (calls-enough r _ (still-ready rs h 0 _) real limit text e′ s))) p
    lines-over : (os : List (Shown Answer)) (t : Told Q) → lines-of (lines-then Q os t) ≡ os ++ lines-of t
    lines-over []       t = refl
    lines-over (o ∷ os) t = cong (o ∷_) (lines-over os t)
    two-is : lines-in (reply Q (go-on h′ limit as-stored q text (calls ws ++ pages rs′))) ≡ countdown left-or-there ws T ++ os₂
    two-is = trans (cong lines-in (resumed Q r real limit text e′ s h′ ws (pages rs′) enough))
      (trans (lines-over (countdown left-or-there ws T) _) (cong (countdown left-or-there ws T ++_) (lines-are (pages rs′) r)))
    together : os₁ ++ os₂ ≡ shows Q (pages (rs ++ rs′)) (start h)
    together = trans (sym (split (pages rs) (pages rs′) (start h))) (cong (λ es → shows Q es (start h)) (sym (pages-after rs rs′)))

  -- Rows of a complete search by rounds, and of a complete search with any fuel
  nothing-lost : (rs : List Request) (n : Nat) → Exhausted (status (whole rs)) → Exhausted (status (search n [] (tree q)))
               → (v : Answer) → v ∈ answers (whole rs) ≅ v ∈ answers (search n [] (tree q))
  nothing-lost rs n x y v = (alone ∘≅ accounted first (tree q) rs) ∘≅ flipped (exact n [] (tree q) y)
    where
    end = snd (serve rs (by-rounds first (tree q)))
    alone : v ∈ answers (whole rs) ≅ (v ∈ answers (whole rs)) ⊎ Left end v
    alone = iso inl (λ { (inl m) → m ; (inr l) → ⊥-elim (nothing-left end x l) }) (λ _ → refl) (λ { (inl _) → refl ; (inr l) → ⊥-elim (nothing-left end x l) })
    flipped : {B C : Set} → B ≅ C → C ≅ B
    flipped f = iso (from f) (to f) (to-from f) (from-to f)
