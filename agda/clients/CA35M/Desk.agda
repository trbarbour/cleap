{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35M, CA32M's second desk doesn't tell a page that stops at an answer from a page of just as many
-- transitions. This holds for every client of Saved.Opening, every store and every way of writing.
--
--   `same-pages`   from a search that is ready, whatever the credit, the commands and the room are;
--   `same-text`    and from the text, whatever is wrong with it or the budget. Only the new transitions have
--                  to be allowed as they were asked for.
--
-- So all that CA34M says of lists of whole pages holds of these, too.
module CA35M.Desk where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_; ≤-refl)
open import Agda.Builtin.Nat using (_-_; _<_)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (Request; _answers-within_; Session; more)
open import CA11J.RoundsStores using (SessionIn) renaming (Keeping to Store)
open import CA19J.Runs using (≤-trans; ≤-both; used-by; quotas)
open import CA20J.Checkpoint using (all-of-it)
open import CA21D.Checking using (smaller)
open import CA22B.Text using (Symbol)
open import CA23D.Limited using (whole; work; page; move-to; there)
open import CA23D.Within as W using (At)
open import CA24A.Declining as G using ()
open import CA25I.Desk using (open-text; tell)
import CA26Q.Desk as D
open D using (reserving)
open import CA27Q.Shared as S using (seen_replaying_adding_reading_leaving_; _with-pages_)
open import CA29K.Room as Room using (passed; ask; table-of; _with-room_)
open import CA30M.Returning using (refuse-it; module Returning)
open import Saved.Header using (as-stored; within)
open import Saved.Opening using (Queries)
open import CA32M.Moving
open import CA32M.Steps
open import CA32M.Right using (as-scanned)
open import CA33M.Planning using (pages-for)
open import CA33M.Lengths using (is-below; isn't-below; up-to)
open import CA35M.Exact

module _ (Q : Queries) (wire : S.Seen Q → List Symbol) (notice full : List Symbol) where
  open Queries Q
  open Returning Q refuse-it wire notice full
  open Room.Sending Q wire notice full using (settle)
  private module Inner = S.Serving Q reserving

  module _ (q : Query) (first : Nat) where
    private
      t = tree q
      N = all-of-it first t
      after : Nat → Session Answer
      after = after-it Q q first

    -- Pages of as many transitions as these make from T on
    as-made : List Request → (T : Nat) → List Request
    as-made rs T = pages-for (made rs (after T))

    private
      few-left : (r : Request) (rs : List Request) (T P : Nat) → quotas (r ∷ rs) ≤ P → quotas rs ≤ P - used-by r (after T)
      few-left r@(k answers-within n) rs T P p = Numbers.rest-covered u (quotas rs) P (≤-trans (u + quotas rs) (n + quotas rs) P (≤-both u n (quotas rs) (quotas rs) (most-made r (after T)) (≤-refl (quotas rs))) p)
        where u = used-by r (after T)

    -- The two desks have the same number and the same budget, but perhaps not the same session.
    same-pages : (rs : List Request) (m C P I S R T : Nat) (h : Store) (x x′ : SessionIn h Answer) → At first t h T x → At first t h T x′ → quotas rs ≤ P
               → serve m (pages-of Q 0 rs) (alone Q q first C P I S T h x with-room R) ≡ serve m (pages-of Q 0 (as-made rs T)) (alone Q q first C P I S T h x′ with-room R)
    same-pages []       m       C P I S R T h x x′ a a′ p = refl
    same-pages (r ∷ rs) zero    C P I S R T h x x′ a a′ p = refl
    same-pages (r@(k answers-within n) ∷ rs) (suc m) C P I S R T h x x′ a a′ p = by (R < length notice + owed (table-of Q d))
      where
      y  = after T
      u  = used-by r y
      rs′ = pages-for (made rs (snd (more r y)))
      d  = alone Q q first C P I S T h x
      d′ = alone Q q first C P I S T h x′
      Same : Served → Served → Set
      Same z z′ = serve-then m (if-paged Q 0 rs) z ≡ serve-then m (if-paged Q 0 rs′) z′
      n≤P : n ≤ P
      n≤P = ≤-trans n (n + quotas rs) P (up-to n (quotas rs)) p
      u≤P : u ≤ P
      u≤P = ≤-trans u n P (most-made r y) n≤P

      -- The whole page, told by the numbers of the other one
      Whole : (v : Nat) (o : S.Seen Q) → Set
      Whole v o = Σ (SessionIn h Answer) λ z → At first t h (T + v) z × (Inner.serve-one (tell 0 (page (whole u))) d′ ≡ (seen o replaying 0 adding v reading 0 leaving alone Q q first C (P - v) I S (T + v) h z))
      g  = page-is Q q first r C P I S T h x a n≤P
      g′ : Whole u (saying Q q first r T y)
      g′ = subst (λ v → Whole v (saying Q q first r T y)) (fst (as-whole r y))
        (subst (λ o → Whole (used-by (whole u) y) o) same-reply (page-is Q q first (whole u) C P I S T h x′ a′ u≤P))
        where
        same-reply : saying Q q first (whole u) T y ≡ saying Q q first r T y
        same-reply = by-parts (more (whole u) y) (more r y) (snd (as-whole r y)) (used-by (whole u) y) u (fst (as-whole r y))
          where
          said : List Answer × Session Answer → Nat → S.Seen Q
          said a v = S.passed (D.told (G.passed (CA23D.Limited.answered (fst a) (T + v) (CA11J.Rounds.state-of (snd a)))))
          by-parts : (a b : List Answer × Session Answer) → a ≡ b → (v w : Nat) → v ≡ w → said a v ≡ said b w
          by-parts a .a refl v .v refl = refl
      z  = fst g
      z′ = fst g′

      goes : (old old′ : S.Desk Q) → Same (taken (just old) R (Inner.serve-one (tell 0 (page r)) d)) (taken (just old′) R (Inner.serve-one (tell 0 (page (whole u))) d′))
      goes old old′ = subst₂ (sym (snd (snd g))) (sym (snd (snd g′))) (if-short (R < length (wire o) + owed (table-of Q (alone Q q first C (P - u) I S (T + u) h z))))
        where
        o = saying Q q first r T y
        subst₂ : {s s₁ s′ s₁′ : S.Served Q} → s ≡ s₁ → s′ ≡ s₁′ → Same (taken (just old) R s) (taken (just old′) R s′) → Same (taken (just old) R s₁) (taken (just old′) R s₁′)
        subst₂ refl refl w = w
        if-short : (b : Bool) → Same (settle b (just old) R (seen o replaying 0 adding u reading 0 leaving alone Q q first C (P - u) I S (T + u) h z)) (settle b (just old′) R (seen o replaying 0 adding u reading 0 leaving alone Q q first C (P - u) I S (T + u) h z′))
        if-short true  = refl
        if-short false = cong ((passed o , (0 , (u , 0))) ∷_) (subst (λ y′ → serve m (pages-of Q 0 rs) (alone Q q first C (P - u) I S (T + u) h z with-room R′) ≡ serve m (pages-of Q 0 (pages-for (made rs y′))) (alone Q q first C (P - u) I S (T + u) h z′ with-room R′))
            (left-later Q q first T r) (same-pages rs m C (P - u) I S R′ (T + u) h z z′ (fst (snd g)) (fst (snd g′)) (few-left r rs T P p)))
          where R′ = R - length (wire o)

      served : (b : Bool) → (C < T) ≡ b → Same (page-with (way-back 0 d) refuse-it 0 r d R) (page-with (way-back 0 d′) refuse-it 0 (whole u) d′ R)
      served true  e rewrite e = if-short (R < length (wire (S.passed (D.told (G.declined T C)))) + owed (table-of Q d))
        where
        if-short : (b : Bool) → Same (settle b (just d) R (declined T C d)) (settle b (just d′) R (declined T C d′))
        if-short true  = refl
        if-short false = refl
      served false e rewrite e = with-way (Inner.serve-one (tell 0 (move-to h)) d) (Inner.serve-one (tell 0 (move-to h)) d′)
        where
        with-way : (w w′ : S.Served Q) → Same (page-with (set-aside w) refuse-it 0 r d R) (page-with (set-aside w′) refuse-it 0 (whole u) d′ R)
        with-way (seen _ replaying _ adding _ reading _ leaving (D.desk C₁ I₁ S₁ N₁ hs₁ with-pages P₁)) (seen _ replaying _ adding _ reading _ leaving (D.desk C₂ I₂ S₂ N₂ hs₂ with-pages P₂)) = goes _ _

      by : (closed : Bool) → Same (unless′ closed (tell 0 (page r)) d R) (unless′ closed (tell 0 (page (whole u))) d′ R)
      by true  = refl
      by false = served (C < T) refl

    --------------------------------------------------------------------
    -- From the text. This follows CA34M.Desk.from-text.

    same-text : (rs : List Request) (b : Budget) (limit T : Nat) (h : Store) → T ≤ N → quotas rs ≤ Budget.allowance b
              → Desks.at-desk Q refuse-it wire notice full b (going-on Q limit q h (text Q q first T) rs) ≡ Desks.at-desk Q refuse-it wire notice full b (going-on Q limit q h (text Q q first T) (as-made rs T))
    same-text rs (budget C P R I S m) limit T h v p = trans (as-scanned Q refuse-it wire notice full m C P R I S k) (trans (starts (R < for-end)) (sym (as-scanned Q refuse-it wire notice full m C P R I S k′)))
      where
      rs′ = as-made rs T
      k  = going-on Q limit q h (text Q q first T) rs
      k′ = going-on Q limit q h (text Q q first T) rs′

      replays : (m′ I′ S′ R′ : Nat) → T ≤ C → serve m′ (ask (tell 0 (work T)) (if-there Q 0 rs)) (fresh Q q first C P I′ S′ T h with-room R′) ≡ serve m′ (ask (tell 0 (work T)) (if-there Q 0 rs′)) (fresh Q q first C P I′ S′ T h with-room R′)
      replays zero     I′ S′ R′ c = refl
      replays (suc m″) I′ S′ R′ c = by (R′ < length notice + owed (table-of Q d))
        where
        d = fresh Q q first C P I′ S′ T h
        g = replay-is Q q first C P I′ S′ T h v c
        Same : Served → Set
        Same z = serve-then m″ (if-there Q 0 rs) z ≡ serve-then m″ (if-there Q 0 rs′) z
        d′ = alone Q q first (C - T) P I′ S′ T h (fst g)
        if-short : (b : Bool) → Same (settle b nothing R′ (seen S.passed (D.told (G.passed there)) replaying T adding 0 reading 0 leaving d′))
        if-short true  = refl
        if-short false = cong ((passed (S.passed (D.told (G.passed there))) , (T , (0 , 0))) ∷_) (same-pages rs m″ (C - T) P I′ S′ _ T h (fst g) (fst g) (fst (snd g)) (fst (snd g)) p)
        by : (closed : Bool) → Same (unless′ closed (tell 0 (work T)) d R′)
        by true  = refl
        by false = subst (λ s → Same (taken nothing R′ s)) (sym (snd (snd g))) (if-short (R′ < length (wire (S.passed (D.told (G.passed there)))) + owed (table-of Q d′)))

      module _ (m′ : Nat) (d₀ : S.Desk Q) where
        Same : Served → Set
        Same z = serve-then m′ (if-opened Q rs) z ≡ serve-then m′ (if-opened Q rs′) z

        said-no : (o : S.Seen Q) (i : Nat) (d : S.Desk Q) → if-opened Q rs (passed o) ≡ if-opened Q rs′ (passed o) → Same (taken (just d₀) R (seen o replaying 0 adding 0 reading i leaving d))
        said-no o i d e = if-short (R < length (wire o) + owed (table-of Q d))
          where
          if-short : (b : Bool) → Same (settle b (just d₀) R (seen o replaying 0 adding 0 reading i leaving d))
          if-short true  = refl
          if-short false = cong (λ c → (passed o , (0 , (0 , i))) ∷ serve m′ c (d with-room (R - length (wire o)))) e

        said-yes : (S′ i : Nat) → T ≤ C → Same (taken (just d₀) R (seen S.passed (D.opened 0 T) replaying 0 adding 0 reading i leaving fresh Q q first C P (I - i) S′ T h))
        said-yes S′ i c = if-short (R < length (wire (S.passed (D.opened 0 T))) + owed (table-of Q (fresh Q q first C P (I - i) S′ T h)))
          where
          if-short : (b : Bool) → Same (settle b (just d₀) R (seen S.passed (D.opened 0 T) replaying 0 adding 0 reading i leaving fresh Q q first C P (I - i) S′ T h))
          if-short true  = refl
          if-short false = cong ((passed (S.passed (D.opened 0 T)) , (0 , (0 , i))) ∷_) (replays m′ (I - i) S′ (R - length (wire (S.passed (D.opened 0 T)))) c)

        opens : (S : Nat) → Same (taken (just d₀) R (Inner.serve-one (open-text limit as-stored q h (text Q q first T)) (S.opening-desk Q C P I S)))
        opens zero    = said-no (S.passed D.no-slot) _ _ refl
        opens (suc S) = readable (within (smaller limit I) (text Q q first T)) refl
          where
          readable : (b : Bool) → within (smaller limit I) (text Q q first T) ≡ b → Same (taken (just d₀) R (Inner.serve-one (open-text limit as-stored q h (text Q q first T)) (S.opening-desk Q C P I (suc S))))
          readable true  w = funded (C < T) refl
            where
            funded : (b : Bool) → (C < T) ≡ b → Same (taken (just d₀) R (Inner.serve-one (open-text limit as-stored q h (text Q q first T)) (S.opening-desk Q C P I (suc S))))
            funded true  e = subst (λ s → Same (taken (just d₀) R s)) (sym (unpaid-is Q q first limit C P I S T h w (is-below C T e))) (said-no (S.passed (D.unfunded T C)) _ _ refl)
            funded false e = subst (λ s → Same (taken (just d₀) R s)) (sym (opening-is Q q first limit C P I S T h w (isn't-below C T e))) (said-yes S _ (isn't-below C T e))
          readable false w rewrite w with I < limit
          ... | true  = said-no (S.passed D.out-of-input) _ _ refl
          ... | false = said-no (S.passed (D.refused _)) _ _ refl

      commands : (m′ : Nat) → serve m′ k (S.opening-desk Q C P I S with-room R) ≡ serve m′ k′ (S.opening-desk Q C P I S with-room R)
      commands zero     = refl
      commands (suc m′) = by (R < length notice + for-end)
        where
        by : (closed : Bool) → serve-then m′ (if-opened Q rs) (unless′ closed (open-text limit as-stored q h (text Q q first T)) (S.opening-desk Q C P I S) R)
                             ≡ serve-then m′ (if-opened Q rs′) (unless′ closed (open-text limit as-stored q h (text Q q first T)) (S.opening-desk Q C P I S) R)
        by true  = refl
        by false = opens m′ (S.opening-desk Q C P I S) S

      starts : Bool → all-lines m k (start C P R I S) ≡ all-lines m k′ (start C P R I S)
      starts _ with R < for-end
      ... | false = commands m
      ... | true  = refl
