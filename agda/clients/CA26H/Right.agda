{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26H, what holds of a search with a credit for replay and an allowance for new work, for
-- every client of Saved.Opening, query, text, store, both numbers and every list of events.
--
--   `both-accounts` all replays and the credit left are the credit given, and all new
--                   transitions and the allowance left are the allowance given;
--   `number-is`     the new transitions are just how far the number went;
--   `recovered`     it is CA24O's search on the same events, with each page's quota cut down
--                   to the allowance of that moment;
--   `agrees`        if the allowance covers the new work of CA24O's search on these events
--                   (`new-work`), all is the same as there, and no page is called short;
--   `quotas-cover`  it does if it covers the quotas of all pages asked for;
--   `short-means`   `out-of-pages` is only said when the full request would have made more
--                   transitions than were left. Then all of them are spent, and
--   `can-store`     the search is where the page ended, and can be stored.
module CA26H.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (Tree; Status; cut; exhausted; _≤_; ≤-refl)
open import Agda.Builtin.Nat using (_-_; _<_)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (Request; _answers-within_)
open import CA11J.RoundsStores using (Keeping; SessionIn; state-in)
open import CA19J.Runs using (≤-trans; ≤-both; +-zero; +-suc; remaining)
open import CA21A.Counting using (ReplyIn; reply-in; more-counted-in; answers-in; left-in; transitions-in)
open import CA21D.Checking using (smaller)
open import CA22B.Text using (Symbol)
open import CA23D.Limited hiding (refused)
import CA23D.Limited as L
open import CA23D.Within as W using (client-of; cost-of; shown-of)
open import CA24O.Opening as O using (Funded; _from-first_; Stepped; _costing_and_; open-funded)
import CA24O.Right as F
open import CA20J.Checkpoint using (all-of-it)
open import Saved.Header using (First; Refusal; save)
import Saved.Opening as S
open S using (Queries; owner-of)
open import CA26H.Paged
open import CA26H.Quota using (Compared; enough; too-few; compared; within-quota)

private variable
  A X : Set

------------------------------------------------------------------------
-- Numbers

private
  below : (a b : Nat) → (a < b) ≡ true → suc a ≤ b
  below zero    (suc b) e = tt
  below (suc a) (suc b) e = below a b e

  above : (a b : Nat) → (a < b) ≡ false → b ≤ a
  above a       zero    e = tt
  above (suc a) (suc b) e = above a b e

  not-below : (a b : Nat) → b ≤ a → (a < b) ≡ false
  not-below a       zero    p = refl
  not-below (suc a) (suc b) p = not-below a b p

  is-below : (a b : Nat) → suc a ≤ b → (a < b) ≡ true
  is-below zero    (suc b) p = refl
  is-below (suc a) (suc b) p = is-below a b p

  itself : (n : Nat) → (n < n) ≡ false
  itself n = not-below n n (≤-refl n)

  not-both : {b : Bool} → b ≡ true → b ≡ false → ⊥
  not-both refl ()

  no : (n : Nat) → suc n ≤ n → ⊥
  no (suc n) p = no n p

  smaller-left : (a b : Nat) → a ≤ b → smaller a b ≡ a
  smaller-left a b p with a < b in e
  ... | true  = refl
  ... | false = antisym b a (above a b e) p
    where
    antisym : (a b : Nat) → a ≤ b → b ≤ a → a ≡ b
    antisym zero    zero    p q = refl
    antisym (suc a) (suc b) p q = cong suc (antisym a b p q)

  smaller-right : (a b : Nat) → suc b ≤ a → smaller a b ≡ b
  smaller-right a b p with a < b in e
  ... | false = refl
  ... | true  = ⊥-elim (no a (≤-trans (suc a) b a (below a b e) (≤-trans b (suc b) a (up b) p)))
    where
    up : (n : Nat) → n ≤ suc n
    up zero    = tt
    up (suc n) = up n

  smaller-below : (a b : Nat) → smaller a b ≤ b
  smaller-below a b with a < b in e
  ... | true  = ≤-trans a (suc a) b (up a) (below a b e)
    where
    up : (n : Nat) → n ≤ suc n
    up zero    = tt
    up (suc n) = up n
  ... | false = ≤-refl b

  beyond : (T n : Nat) → (T + n) - T ≡ n
  beyond zero    n = refl
  beyond (suc T) n = beyond T n

  and-rest : (n C : Nat) → n ≤ C → n + (C - n) ≡ C
  and-rest zero    C       p = refl
  and-rest (suc n) (suc C) p = cong suc (and-rest n C p)

  all-gone : (n : Nat) → n - n ≡ 0
  all-gone zero    = refl
  all-gone (suc n) = all-gone n

  assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  assoc zero    b c = refl
  assoc (suc a) b c = cong suc (assoc a b c)

  up-to : (a n : Nat) → a ≤ a + n
  up-to zero    n = tt
  up-to (suc a) n = up-to a n

  rest-covered : (u m C : Nat) → u + m ≤ C → m ≤ C - u
  rest-covered zero    m C       p = p
  rest-covered (suc u) m (suc C) p = rest-covered u m C p

  first-covered : (u m C : Nat) → u + m ≤ C → u ≤ C
  first-covered u m C = ≤-trans u (u + m) C (up-to u m)

  minus-both : (P a b : Nat) → (P - a) - b ≡ P - (a + b)
  minus-both P       zero    b       = refl
  minus-both zero    (suc a) zero    = refl
  minus-both zero    (suc a) (suc b) = refl
  minus-both (suc P) (suc a) b       = minus-both P a b

------------------------------------------------------------------------
-- One step of CA23D's client

private
  -- A verdict on a replay adds nothing.
  no-page : (T C : Nat) (z : Standing A) → gone T (verdict C z) ≡ 0
  no-page T C       (ready _ _)       = refl
  no-page T zero    (replaying _ _ _) = refl
  no-page T (suc _) (replaying _ _ _) = refl
  no-page T C       L.refused         = refl

  verdict-passes : (short : Bool) (k C : Nat) (z : Standing A) → judged short k (verdict C z) ≡ passed (verdict C z)
  verdict-passes b k C       (ready _ _)       = refl
  verdict-passes b k zero    (replaying _ _ _) = refl
  verdict-passes b k (suc _) (replaying _ _ _) = refl
  verdict-passes b k C       L.refused         = refl

  -- Whatever a page is called, its answers, number and status are those of the search.
  plain : Seen A → Shown A
  plain (passed o)          = o
  plain (out-of-pages vs T) = answered vs T cut

  plain-is : (short : Bool) (k : Nat) (o : Shown A) → plain (judged short k o) ≡ o
  plain-is short k (answered vs T st) = by short (length vs < k) st
    where
    by : (a b : Bool) (st : Status) → plain (stopped a b vs T st) ≡ answered vs T st
    by true  true  cut       = refl
    by true  true  exhausted = refl
    by true  false st        = refl
    by false b     st        = refl
  plain-is short k there             = refl
  plain-is short k (suspended _)     = refl
  plain-is short k (out-of-credit _) = refl
  plain-is short k no-such-number    = refl

  number-in : Client A → Nat
  number-in (client T _ _) = T

module _ {S : Set} (build : S → Tree A) (first : Nat) (s : S) where

  private
    go = step build first s

    added-in : (T C : Nat) {h : Keeping} (m : ReplyIn h A) → gone T (shown-of (turned h T C m)) ≡ transitions-in m
    added-in T C (reply-in _ _ n) = beyond T n

    told-adds : (n T C T′ C′ : Nat) (z : Standing A) → gone T (shown-of (told n (client T′ C′ z))) ≡ 0
    told-adds n T C T′ C′ z = no-page T C′ z

    worked-adds : (T C R : Nat) {h : Keeping} (m : ReplyIn h A) → (gone T (shown-of (worked h T C R m)) ≡ 0) × (number-in (client-of (worked h T C R m)) ≡ T)
    worked-adds T C R {h} (reply-in _ x n) = told-adds n T C T (C - n) (settled h (R - n) x) , refl

    -- An event that isn't a page of a ready search.
    adds-none : (e : Event) (T C : Nat) (z : Standing A) → (gone T (shown-of (go e (client T C z))) ≡ 0) × (number-in (client-of (go e (client T C z))) ≡ T)
            → number-in (client-of (go e (client T C z))) ≡ T + gone T (shown-of (go e (client T C z)))
    adds-none e T C z (a , b) = trans b (trans (sym (+-zero T)) (cong (T +_) (sym a)))

  -- The number goes on by what is added, and by nothing else.
  step-number : (e : Event) (T C : Nat) (z : Standing A) → number-in (client-of (go e (client T C z))) ≡ T + gone T (shown-of (go e (client T C z)))
  step-number (page r) T C (ready h x) = by (more-counted-in h r x)
    where
    by : (m : ReplyIn h A) → number-in (client-of (turned h T C m)) ≡ T + gone T (shown-of (turned h T C m))
    by (reply-in _ _ n) = cong (T +_) (sym (beyond T n))
  step-number e@(work w)    T C z@(replaying h r x) = adds-none e T C z (worked-adds T C (suc r) (more-counted-in h (whole (granted w C (suc r))) x))
  step-number e@(work w)    T C z@(ready _ _)       = adds-none e T C z (refl , refl)
  step-number e@(work w)    T C z@L.refused         = adds-none e T C z (refl , refl)
  step-number e@(page r)    T C z@(replaying _ _ _) = adds-none e T C z (no-page T C z , refl)
  step-number e@(page r)    T C z@L.refused         = adds-none e T C z (refl , refl)
  step-number e@(move-to h) T C z@(replaying _ _ _) = adds-none e T C z (no-page T C (missing-from h T _) , refl)
  step-number e@(move-to h) T C z@(ready _ _)       = adds-none e T C z (no-page T C (missing-from h T _) , refl)
  step-number e@(move-to h) T C z@L.refused         = adds-none e T C z (refl , refl)

  private
    zero-within : {n : Nat} (P : Nat) → n ≡ 0 → n ≤ P
    zero-within P e = subst (_≤ P) (sym e) tt

  -- With the quota cut down, no step adds more than what is left.
  step-within : (P : Nat) (e : Event) (T C : Nat) (z : Standing A) → gone T (shown-of (go (within-pages P e) (client T C z))) ≤ P
  step-within P (page (k answers-within q)) T C (ready h x) =
    subst (_≤ P) (sym (added-in T C (more-counted-in h (k answers-within smaller q P) x))) (≤-trans (transitions-in (more-counted-in h (k answers-within smaller q P) x)) (smaller q P) P (within-quota h k (smaller q P) x) (smaller-below q P))
  step-within P (page (k answers-within q)) T C z@(replaying _ _ _) = zero-within P (no-page T C z)
  step-within P (page (k answers-within q)) T C L.refused           = tt
  step-within P (work w)    T C (replaying h r x) = zero-within P (fst (worked-adds T C (suc r) (more-counted-in h (whole (granted w C (suc r))) x)))
  step-within P (work w)    T C (ready _ _)       = tt
  step-within P (work w)    T C L.refused         = tt
  step-within P (move-to h) T C (replaying _ _ _) = zero-within P (no-page T C (missing-from h T _))
  step-within P (move-to h) T C (ready _ _)       = zero-within P (no-page T C (missing-from h T _))
  step-within P (move-to h) T C L.refused         = tt

  -- A step whose new work is covered is the same as without an allowance, and is so called.
  Same : (P : Nat) → Event → Client A → Set
  Same P e c = (go (within-pages P e) c ≡ go e c) × (judged (clipped P e) (wanted-by e) (shown-of (go e c)) ≡ passed (shown-of (go e c)))

  private
    -- Two quotas for one page, by whether the request's own is covered.
    page-covered : (P k q T C : Nat) (h : Keeping) (x : SessionIn h A) → transitions-in (more-counted-in h (k answers-within q) x) ≤ P → (b : Bool) → (P < q) ≡ b
                 → Same P (page (k answers-within q)) (client T C (ready h x))
    page-covered P k q T C h x p false e = cong (λ n → go (page (k answers-within n)) (client T C (ready h x))) (smaller-left q P (above P q e)) , by (more-counted-in h (k answers-within q) x)
      where
      by : (m : ReplyIn h A) → judged (P < q) k (shown-of (turned h T C m)) ≡ passed (shown-of (turned h T C m))
      by (reply-in vs y n) = cong (λ b → stopped b (length vs < k) vs (T + n) (state-in h y)) e
    page-covered P k q T C h x p true  e = on (compared h k P x) (remaining (suc P) q (below P q e))
      where
      Result = Same P (page (k answers-within q)) (client T C (ready h x))
      on : Compared h k P x → (Σ Nat λ d → q ≡ suc P + d) → Result
      on (too-few _ _ _ more) (d , i) = ⊥-elim (no P (≤-trans (suc P) (transitions-in (more-counted-in h (k answers-within q) x)) P (subst (λ n → suc P ≤ transitions-in (more-counted-in h (k answers-within n) x)) (trans (+-suc P d) (sym i)) (more d)) p))
      on (enough same ends)   (d , i) = cong (turned h T C) (trans (cong (λ n → more-counted-in h (k answers-within n) x) (smaller-right q P (below P q e))) (sym alike)) , subst (λ m → judged (P < q) k (shown-of (turned h T C m)) ≡ passed (shown-of (turned h T C m))) (sym alike) (called (more-counted-in h (k answers-within P) x) ends)
        where
        alike : more-counted-in h (k answers-within q) x ≡ more-counted-in h (k answers-within P) x
        alike = trans (cong (λ n → more-counted-in h (k answers-within n) x) (trans i (sym (+-suc P d)))) (same (suc d))
        called : (m : ReplyIn h A) → (length (answers-in m) ≡ k) ⊎ (state-in h (left-in m) ≡ exhausted) → judged (P < q) k (shown-of (turned h T C m)) ≡ passed (shown-of (turned h T C m))
        called (reply-in vs y n) (inl i) = trans (cong (λ b → stopped (P < q) b vs (T + n) (state-in h y)) (trans (cong (λ m → length vs < m) (sym i)) (itself (length vs)))) (many (P < q) (state-in h y))
          where
          many : (a : Bool) (st : Status) → stopped a false vs (T + n) st ≡ passed (answered vs (T + n) st)
          many true  st = refl
          many false st = refl
        called (reply-in vs y n) (inr i) = subst (λ st → stopped (P < q) (length vs < k) vs (T + n) st ≡ passed (answered vs (T + n) st)) (sym i) (ended (P < q) (length vs < k))
          where
          ended : (a b : Bool) → stopped a b vs (T + n) exhausted ≡ passed (answered vs (T + n) exhausted)
          ended true  true  = refl
          ended true  false = refl
          ended false b     = refl

    worked-same : (T C R : Nat) {h : Keeping} (m : ReplyIn h A) → judged false 0 (shown-of (worked h T C R m)) ≡ passed (shown-of (worked h T C R m))
    worked-same T C R {h} (reply-in _ x n) = verdict-passes false 0 (C - n) (settled h (R - n) x)

  step-same : (P : Nat) (e : Event) (T C : Nat) (z : Standing A) → gone T (shown-of (go e (client T C z))) ≤ P → Same P e (client T C z)
  step-same P (page (k answers-within q)) T C (ready h x)         p = page-covered P k q T C h x (subst (_≤ P) (added-in T C (more-counted-in h (k answers-within q) x)) p) (P < q) refl
  step-same P (page (k answers-within q)) T C z@(replaying _ _ _) p = refl , verdict-passes (P < q) k C z
  step-same P (page (k answers-within q)) T C L.refused           p = refl , refl
  step-same P (work w)    T C (replaying h r x) p = refl , worked-same T C (suc r) (more-counted-in h (whole (granted w C (suc r))) x)
  step-same P (work w)    T C (ready _ _)       p = refl , refl
  step-same P (work w)    T C L.refused         p = refl , refl
  step-same P (move-to h) T C (replaying _ _ _) p = refl , verdict-passes false 0 C (missing-from h T _)
  step-same P (move-to h) T C (ready _ _)       p = refl , verdict-passes false 0 C (missing-from h T _)
  step-same P (move-to h) T C L.refused         p = refl , refl

  -- What `out-of-pages` says of the page that was asked for.
  record Short (P : Nat) (e : Event) (T C : Nat) (z : Standing A) (vs : List A) (T′ : Nat) : Set where
    field
      all-spent   : gone T (shown-of (go (within-pages P e) (client T C z))) ≡ P
      needed-more : suc P ≤ gone T (shown-of (go e (client T C z)))
      too-few-yet : suc (length vs) ≤ wanted-by e
      stands      : Σ Keeping λ h → Σ (SessionIn h A) λ x → client-of (go (within-pages P e) (client T C z)) ≡ client T′ C (ready h x)

  private
    -- Only a clipped page with too few answers that could go on is called short.
    when-short : (a : Bool) (k : Nat) (vs ws : List A) (T T′ : Nat) (st : Status) → stopped a (length vs < k) vs T st ≡ out-of-pages ws T′
               → (a ≡ true) × ((suc (length vs) ≤ k) × ((st ≡ cut) × ((vs ≡ ws) × (T ≡ T′))))
    when-short a k vs ws T T′ st e with length vs < k in i
    when-short true  k vs ws T T′ cut       e | true  = refl , (below (length vs) k i , (refl , (cong answers-of e , cong number-at e)))
      where
      answers-of : Seen A → List A
      answers-of (out-of-pages vs _) = vs
      answers-of (passed _)          = []
      number-at : Seen A → Nat
      number-at (out-of-pages _ T) = T
      number-at (passed _)         = 0
    when-short true  k vs ws T T′ exhausted () | true
    when-short true  k vs ws T T′ st        () | false
    when-short false k vs ws T T′ st        () | _

    never-short : {o : Shown A} {vs : List A} {T : Nat} {m : Seen A} → m ≡ passed o → m ≡ out-of-pages vs T → ⊥
    never-short refl ()

  step-short : (P : Nat) (e : Event) (T C : Nat) (z : Standing A) {vs : List A} {T′ : Nat}
             → judged (clipped P e) (wanted-by e) (shown-of (go (within-pages P e) (client T C z))) ≡ out-of-pages vs T′ → Short P e T C z vs T′
  step-short P e@(page (k answers-within q)) T C z@(ready h x) {vs} {T′} i = by (P < q) refl
    where
    by : (b : Bool) → (P < q) ≡ b → Short P e T C z vs T′
    by false j = ⊥-elim (unclipped (more-counted-in h (k answers-within smaller q P) x) i)
      where
      unclipped : (m : ReplyIn h A) → judged (P < q) k (shown-of (turned h T C m)) ≡ out-of-pages vs T′ → ⊥
      unclipped (reply-in ws y n) i = not-both (fst (when-short (P < q) k ws vs (T + n) T′ (state-in h y) i)) j
    by true  j = on (compared h k P x) (remaining (suc P) q (below P q j))
      where
      clip : smaller q P ≡ P
      clip = smaller-right q P (below P q j)
      i′ : judged (P < q) k (shown-of (turned h T C (more-counted-in h (k answers-within P) x))) ≡ out-of-pages vs T′
      i′ = subst (λ n → judged (P < q) k (shown-of (turned h T C (more-counted-in h (k answers-within n) x))) ≡ out-of-pages vs T′) clip i
      finished : (m : ReplyIn h A) → (length (answers-in m) ≡ k) ⊎ (state-in h (left-in m) ≡ exhausted) → judged (P < q) k (shown-of (turned h T C m)) ≡ out-of-pages vs T′ → ⊥
      finished (reply-in ws y n) (inl a) i = no (length ws) (subst (suc (length ws) ≤_) (sym a) (fst (snd (when-short (P < q) k ws vs (T + n) T′ (state-in h y) i))))
      finished (reply-in ws y n) (inr a) i = apart (trans (sym a) (fst (snd (snd (when-short (P < q) k ws vs (T + n) T′ (state-in h y) i)))))
        where
        apart : exhausted ≡ cut → ⊥
        apart ()
      on : Compared h k P x → (Σ Nat λ d → q ≡ suc P + d) → Short P e T C z vs T′
      on (enough _ ends)         _       = ⊥-elim (finished (more-counted-in h (k answers-within P) x) ends i′)
      on (too-few _ few all more) (d , a) = record
        { all-spent   = trans (cong (λ n → gone T (shown-of (turned h T C (more-counted-in h (k answers-within n) x)))) clip) (trans (added-in T C (more-counted-in h (k answers-within P) x)) all)
        ; needed-more = subst (suc P ≤_) (sym (added-in T C (more-counted-in h (k answers-within q) x))) (subst (λ n → suc P ≤ transitions-in (more-counted-in h (k answers-within n) x)) (trans (+-suc P d) (sym a)) (more d))
        ; too-few-yet = fewer (more-counted-in h (k answers-within P) x) i′
        ; stands      = h , (left-in (more-counted-in h (k answers-within P) x) , trans (cong (λ n → client-of (turned h T C (more-counted-in h (k answers-within n) x))) clip) (there-now (more-counted-in h (k answers-within P) x) i′))
        }
        where
        fewer : (m : ReplyIn h A) → judged (P < q) k (shown-of (turned h T C m)) ≡ out-of-pages vs T′ → suc (length vs) ≤ k
        fewer (reply-in ws y n) i = let _ , (f , (_ , (g , _))) = when-short (P < q) k ws vs (T + n) T′ (state-in h y) i in subst (λ vs → suc (length vs) ≤ k) g f
        there-now : (m : ReplyIn h A) → judged (P < q) k (shown-of (turned h T C m)) ≡ out-of-pages vs T′ → client-of (turned h T C m) ≡ client T′ C (ready h (left-in m))
        there-now (reply-in ws y n) i = let _ , (_ , (_ , (_ , g))) = when-short (P < q) k ws vs (T + n) T′ (state-in h y) i in cong (λ T → client T C (ready h y)) g
  step-short P (page (k answers-within q)) T C z@(replaying _ _ _) i = ⊥-elim (never-short (verdict-passes (P < q) k C z) i)
  step-short P (page (k answers-within q)) T C L.refused           ()
  step-short P (work w)    T C (replaying h r x) i = ⊥-elim (never-short (worked-same T C (suc r) (more-counted-in h (whole (granted w C (suc r))) x)) i)
  step-short P (work w)    T C (ready _ _)       ()
  step-short P (work w)    T C L.refused         ()
  step-short P (move-to h) T C (replaying _ _ _) i = ⊥-elim (never-short (verdict-passes false 0 C (missing-from h T _)) i)
  step-short P (move-to h) T C (ready _ _)       i = ⊥-elim (never-short (verdict-passes false 0 C (missing-from h T _)) i)
  step-short P (move-to h) T C L.refused         ()

------------------------------------------------------------------------
-- An opened text

mapped : (A → X) → List A → List X
mapped f []       = []
mapped f (x ∷ xs) = f x ∷ mapped f xs

module _ (Q : Queries) where
  open Queries Q

  private variable
    q : Query

  sight : Handled Q q → Seen Answer
  sight (o replaying _ adding _ and _) = o

  again new : Handled Q q → Nat
  again (_ replaying n adding _ and _) = n
  new   (_ replaying _ adding n and _) = n

  next : Handled Q q → Paged Q q
  next (_ replaying _ adding _ and r) = r

  funded-in : Paged Q q → Funded Q q
  funded-in (r with-pages _) = r

  allowance-in number-now credit-in : Paged Q q → Nat
  allowance-in (_ with-pages P) = P
  number-now   (r with-pages _) = number-of Q r
  credit-in    (r with-pages _) = F.credit Q r

  after : List Event → Paged Q q → Paged Q q
  after []       r = r
  after (e ∷ es) r = after es (next (handle Q e r))

  replayed added : List Event → Paged Q q → Nat
  replayed []       r = 0
  replayed (e ∷ es) r = again (handle Q e r) + replayed es (next (handle Q e r))
  added    []       r = 0
  added    (e ∷ es) r = new (handle Q e r) + added es (next (handle Q e r))

  -- The events with each quota cut down to what was left then.
  history : List Event → Paged Q q → List Event
  history []       r = []
  history (e ∷ es) r = within-pages (allowance-in r) e ∷ history es (next (handle Q e r))

  -- The new work of CA24O's search, which has no allowance.
  new-work : List Event → Funded Q q → Nat
  new-work []       r = 0
  new-work (e ∷ es) r = by (O.handle Q e r)
    where
    by : Stepped Q q → Nat
    by (o costing _ and r′) = gone (number-of Q r) o + new-work es r′

  ----------------------------------------------------------------------
  -- Both accounts

  new-accounts : (es : List Event) (r : Paged Q q) → added es r + allowance-in (after es r) ≡ allowance-in r
  new-accounts []       r = refl
  new-accounts {q} (e ∷ es) (c@(client T C z) from-first first with-pages P) with step tree first q (within-pages P e) c | step-within tree first q P e T C z
  ... | o costing n then c′ | p = trans (assoc (gone T o) _ _) (trans (cong (gone T o +_) (new-accounts es ((c′ from-first first) with-pages (P - gone T o)))) (and-rest (gone T o) P p))

  number-is : (es : List Event) (r : Paged Q q) → number-now (after es r) ≡ number-now r + added es r
  number-is []       r = sym (+-zero (number-now r))
  number-is {q} (e ∷ es) (c@(client T C z) from-first first with-pages P) with step tree first q (within-pages P e) c | step-number tree first q (within-pages P e) T C z
  ... | o costing n then c′@(client T′ _ _) | i = trans (number-is es ((c′ from-first first) with-pages (P - gone T o))) (trans (cong (_+ added es ((c′ from-first first) with-pages (P - gone T o))) i) (assoc T (gone T o) _))

  -- What CA24O shows and charges, whatever a page is called.
  as-shown : Line Q → Shown Answer × Nat
  as-shown (o , (n , _)) = plain o , n

  record Recovered (es : List Event) (r : Paged Q q) : Set where
    field
      same-seen     : mapped as-shown (see Q es r) ≡ F.shows Q (history es r) (funded-in r)
      same-replayed : replayed es r ≡ F.charges Q (history es r) (funded-in r)
      same-after    : funded-in (after es r) ≡ F.after Q (history es r) (funded-in r)

  private
    seen-same : (es : List Event) (r : Paged Q q) → mapped as-shown (see Q es r) ≡ F.shows Q (history es r) (funded-in r)
    seen-same []       (_ from-first _ with-pages _) = refl
    seen-same {q} (e ∷ es) (c@(client T C z) from-first first with-pages P) with step tree first q (within-pages P e) c
    ... | o costing n then c′ = trans (cong (λ o → (o , n) ∷ mapped as-shown (see Q es (c′ from-first first with-pages (P - gone T o₀)))) (plain-is (clipped P e) (wanted-by e) o)) (cong ((o , n) ∷_) (seen-same es (c′ from-first first with-pages (P - gone T o))))
      where o₀ = o

    replayed-same : (es : List Event) (r : Paged Q q) → replayed es r ≡ F.charges Q (history es r) (funded-in r)
    replayed-same []       (_ from-first _ with-pages _) = refl
    replayed-same {q} (e ∷ es) (c@(client T C z) from-first first with-pages P) with step tree first q (within-pages P e) c
    ... | o costing n then c′ = cong (n +_) (replayed-same es (c′ from-first first with-pages (P - gone T o)))

    after-same : (es : List Event) (r : Paged Q q) → funded-in (after es r) ≡ F.after Q (history es r) (funded-in r)
    after-same []       (_ from-first _ with-pages _) = refl
    after-same {q} (e ∷ es) (c@(client T C z) from-first first with-pages P) with step tree first q (within-pages P e) c
    ... | o costing n then c′ = after-same es (c′ from-first first with-pages (P - gone T o))

  recovered : (es : List Event) (r : Paged Q q) → Recovered es r
  recovered es r = record { same-seen = seen-same es r ; same-replayed = replayed-same es r ; same-after = after-same es r }

  ----------------------------------------------------------------------
  -- An allowance that covers all

  -- What CA24O shows, with each page called a full one, and its two charges.
  unlimited : List Event → Funded Q q → List (Line Q)
  unlimited []       r = []
  unlimited (e ∷ es) r = by (O.handle Q e r)
    where
    by : Stepped Q q → List (Line Q)
    by (o costing n and r′) = (passed o , (n , gone (number-of Q r) o)) ∷ unlimited es r′

  record Agrees (es : List Event) (r : Funded Q q) (P : Nat) : Set where
    constructor alike
    field
      seen-as  : see Q es (r with-pages P) ≡ unlimited es r
      after-as : after es (r with-pages P) ≡ (F.after Q es r with-pages (P - new-work es r))

  private
    Alike : List Event → Funded Q q → Nat → Set
    Alike es r P = (see Q es (r with-pages P) ≡ unlimited es r) × (after es (r with-pages P) ≡ (F.after Q es r with-pages (P - new-work es r)))

    all-alike : (es : List Event) (r : Funded Q q) (P : Nat) → new-work es r ≤ P → Alike es r P
    all-alike []       (_ from-first _) P p = refl , refl
    all-alike {q} (e ∷ es) (c@(client T C z) from-first first) P p with step tree first q e c | step tree first q (within-pages P e) c | step-same tree first q P e T C z
    ... | o costing n then c′ | m | same with same (first-covered (gone T o) (new-work es (c′ from-first first)) P p)
    ... | refl , called =
      let seen , rest = all-alike es (c′ from-first first) (P - gone T o) (rest-covered (gone T o) (new-work es (c′ from-first first)) P p) in
        trans (cong (λ s → (s , (n , gone T o)) ∷ see Q es (c′ from-first first with-pages (P - gone T o))) called) (cong ((passed o , (n , gone T o)) ∷_) seen)
      , trans rest (cong (F.after Q es (c′ from-first first) with-pages_) (minus-both P (gone T o) (new-work es (c′ from-first first))))

  agrees : (es : List Event) (r : Funded Q q) (P : Nat) → new-work es r ≤ P → Agrees es r P
  agrees es r P p = let seen , rest = all-alike es r P p in alike seen rest

  -- It is enough to add up the quotas.
  quotas : List Event → Nat
  quotas []                              = 0
  quotas (page (_ answers-within n) ∷ es) = n + quotas es
  quotas (work _ ∷ es)                   = quotas es
  quotas (move-to _ ∷ es)                = quotas es

  private
    quota-of : Event → Nat
    quota-of (page (_ answers-within n)) = n
    quota-of (work _)                    = 0
    quota-of (move-to _)                 = 0

    quotas-are : (e : Event) (es : List Event) → quotas (e ∷ es) ≡ quota-of e + quotas es
    quotas-are (page (_ answers-within n)) es = refl
    quotas-are (work _)                    es = refl
    quotas-are (move-to _)                 es = refl

    own-quota : (q : Query) (first : Nat) (e : Event) (T C : Nat) (z : Standing Answer) → gone T (shown-of (step tree first q e (client T C z))) ≤ quota-of e
    own-quota q first e T C z = subst (λ e′ → gone T (shown-of (step tree first q e′ (client T C z))) ≤ quota-of e) (uncut e) (step-within tree first q (quota-of e) e T C z)
      where
      uncut : (e : Event) → within-pages (quota-of e) e ≡ e
      uncut (page (k answers-within n)) = cong (λ m → page (k answers-within m)) (smaller-left n n (≤-refl n))
      uncut (work _)                    = refl
      uncut (move-to _)                 = refl

  quotas-cover : (es : List Event) (r : Funded Q q) → new-work es r ≤ quotas es
  quotas-cover []       r = tt
  quotas-cover {q} (e ∷ es) (c@(client T C z) from-first first) with step tree first q e c | own-quota q first e T C z
  ... | o costing n then c′ | p = subst (gone T o + new-work es (c′ from-first first) ≤_) (sym (quotas-are e es)) (≤-both (gone T o) (quota-of e) (new-work es (c′ from-first first)) (quotas es) p (quotas-cover es (c′ from-first first)))

  ----------------------------------------------------------------------
  -- A page that the allowance stopped

  private
    split : (e : Event) (c : Client Answer) (first P : Nat) (q : Query) → let m = step tree first q (within-pages P e) c in
            (sight {q} (handle Q e ((c from-first first) with-pages P)) ≡ judged (clipped P e) (wanted-by e) (shown-of m))
            × (next {q} (handle Q e ((c from-first first) with-pages P)) ≡ ((client-of m from-first first) with-pages (P - gone (number-in c) (shown-of m))))
    split e c@(client T C z) first P q with step tree first q (within-pages P e) c
    ... | o costing n then c′ = refl , refl

  record Stopped (e : Event) (r : Paged Q q) (vs : List Answer) (T′ : Nat) : Set where
    field
      nothing-left : allowance-in (next (handle Q e r)) ≡ 0
      would-exceed : suc (allowance-in r) ≤ new-work (e ∷ []) (funded-in r)
      too-few-yet  : suc (length vs) ≤ wanted-by e
      stands-there : number-now (next (handle Q e r)) ≡ T′
      can-store    : Σ Nat λ first → text-of Q (next (handle Q e r)) ≡ just (save (owner-of Q q) first T′)

  short-means : (e : Event) (r : Paged Q q) {vs : List Answer} {T′ : Nat} → sight (handle Q e r) ≡ out-of-pages vs T′ → Stopped e r vs T′
  short-means {q} e (c@(client T C z) from-first first with-pages P) {vs} {T′} i =
    let seen , goes-to = split e c first P q
        m = step tree first q (within-pages P e) c
        s = step-short tree first q P e T C z (trans (sym seen) i)
        h , (x , at) = Short.stands s
        here : next {q} (handle Q e ((c from-first first) with-pages P)) ≡ ((client T′ C (ready h x) from-first first) with-pages 0)
        here = trans goes-to (trans (cong (λ c → (c from-first first) with-pages (P - gone T (shown-of m))) at) (cong (λ n → (client T′ C (ready h x) from-first first) with-pages n) (trans (cong (P -_) (Short.all-spent s)) (all-gone P))))
    in record
      { nothing-left = cong allowance-in here
      ; would-exceed = subst (suc P ≤_) (one-only q first) (Short.needed-more s)
      ; too-few-yet  = Short.too-few-yet s
      ; stands-there = cong number-now here
      ; can-store    = first , cong (text-of Q) here }
    where
    one-only : (q : Query) (first : Nat) → gone T (shown-of (step tree first q e c)) ≡ new-work {q} (e ∷ []) (c from-first first)
    one-only q first with step tree first q e c
    ... | o costing n then c′ = sym (+-zero (gone T o))

  ----------------------------------------------------------------------
  -- From a text

  -- Refused as by Saved, whatever the two numbers.
  text-first : (C P limit : Nat) (w : First) (q : Query) (h : Keeping) (text : List Symbol) {why : Refusal} → S.open-text Q limit w q h text ≡ S.refused why → open-paged Q C P limit w q h text ≡ refused why
  text-first C P limit w q h text e with open-funded Q C limit w q h text | F.text-first Q C limit w q h text e
  ... | _ | refl = refl

  opened-as : (C P limit : Nat) (w : First) (q : Query) (h : Keeping) (text : List Symbol) {r : Funded Q q} → open-funded Q C limit w q h text ≡ O.opened r → open-paged Q C P limit w q h text ≡ opened (r with-pages P)
  opened-as C P limit w q h text e with open-funded Q C limit w q h text
  opened-as C P limit w q h text refl | _ = refl

  module _ {h : Keeping} {text : List Symbol} {C : Nat} {r : Funded Q q} (o : F.Opening Q q h text C r) (P : Nat) (es : List Event) where
    private
      start = r with-pages P
      hs = history es start
      module R = Recovered (recovered es start)

    both-accounts : (replayed es start + credit-in (after es start) ≡ C) × (added es start + allowance-in (after es start) ≡ P)
    both-accounts = trans (cong (_+ credit-in (after es start)) R.same-replayed) (trans (cong (F.charges Q hs r +_) (trans (credit-is (after es start)) (cong (F.credit Q) R.same-after))) (F.accounts Q o hs)) , new-accounts es start
      where
      credit-is : (r : Paged Q q) → credit-in r ≡ F.credit Q (funded-in r)
      credit-is (_ with-pages _) = refl

    never-more : (replayed es start ≤ C) × (added es start ≤ P)
    never-more = let a , b = both-accounts in subst (replayed es start ≤_) a (up-to (replayed es start) (credit-in (after es start))) , subst (added es start ≤_) b (up-to (added es start) (allowance-in (after es start)))

    never-refused : F.Opening.number o ≤ all-of-it (F.Opening.first o) (tree q) → F.standing Q (funded-in (after es start)) ≡ L.refused → ⊥
    never-refused p e = F.never-refused Q o p hs (trans (cong (F.standing Q) (sym R.same-after)) e)
