{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34M, what CA32M's second desk makes of one given schedule, for every client of Saved.Opening, every
-- store and every way of writing. The desk declines a page if the number at which it begins isn't free.
--
--   `Got`          the pages that were made: one after the other, and each began within what is free;
--   `from-pages`   that is so from a search that is ready, whatever the commands and the room are;
--   `from-text`    and from the text, whatever is wrong with it or the budget;
--   `began`        whoever made more than some first pages make had the number after them free;
--   `all-told`     whoever was told all pages had the number free at which the last one begins. In a search
--                  that is over before, that is its end;
--   `is-reserved`  so much is enough, too.
module CA34M.Desk where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_; ≤-refl)
open import Agda.Builtin.Nat using (_-_; _<_)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (Session; more)
open import CA11J.RoundsStores using (SessionIn) renaming (Keeping to Store)
open import CA19J.Runs using (≤-trans; +-zero; one-too-many; used-by)
open import CA20J.Checkpoint using (all-of-it)
open import CA21D.Checking using (smaller)
open import CA22B.Text using (Symbol)
open import CA23D.Limited using (whole; client; work; page; move-to; answered; there)
open import CA23D.Within as W using (At)
open import CA24A.Declining as G using ()
open import CA25I.Desk using (held; open-text; tell)
import CA26Q.Desk as D
open D using (reserving)
open import CA27Q.Shared as S using (seen_replaying_adding_reading_leaving_; _with-pages_)
import CA29K.Right as KR
open import CA29K.Room as Room using (Shows; passed; Line; done; ask; table-of; _with-room_)
open import CA30M.Returning using (refuse-it; module Returning)
open import Saved.Header using (as-stored; within)
open import Saved.Opening using (Queries)
open import CA32M.Moving
open import CA32M.Steps
open import CA32M.Right using (as-scanned; reserve)
open import CA33M.Planning using (pages-for)
open import CA33M.Lengths
import CA33M.Reach as Reach
open import CA34M.Schedules

-- The page of a line, if it was made and sent as it was asked for
is-page : {Q : Queries} → Shows Q → Nat
is-page (passed (S.passed (D.told (G.passed (answered _ _ _))))) = 1
is-page _                                                        = 0

pages-told : {Q : Queries} → List (Line Q) → Nat
pages-told []             = 0
pages-told ((o , _) ∷ ls) = is-page o + pages-told ls

module _ (Q : Queries) (wire : S.Seen Q → List Symbol) (notice full : List Symbol) where
  open Queries Q
  open Returning Q refuse-it wire notice full
  open Room.Sending Q wire notice full using (as-lines; settle)
  private module Inner = S.Serving Q reserving

  all-new : List (Line Q) → Nat
  all-new = KR.all-new Q wire notice full

  module _ (q : Query) (first : Nat) where
    private
      t = tree q
      N = all-of-it first t
      after : Nat → Session Answer
      after = after-it Q q first

    -- a new transitions and k pages that were told, from T on and with C free. Either nothing was made, or the
    -- first page began within C, and the others go on after it.
    None : (a k : Nat) → Set
    None a k = (a ≡ 0) × (k ≡ 0)

    Got     : (C T : Nat) → List Nat → (a k : Nat) → Set
    Page-of : (C T n : Nat) → List Nat → (a k : Nat) → Set
    Got C T []       a k = None a k
    Got C T (n ∷ ns) a k = None a k ⊎ Page-of C T n ns a k
    Page-of C T n ns a k = let u = used-by (whole n) (after T) in
      (T ≤ C) × (Σ Nat λ a′ → Σ Nat λ k′ → (a ≡ u + a′) × ((k ≤ suc k′) × Got C (T + u) ns a′ k′))

    stops : {C T a k : Nat} (ns : List Nat) → None a k → Got C T ns a k
    stops []       e = e
    stops (_ ∷ _) e = inl e

    private
      none-later : (C : Nat) (hs : D.Table Q) → let ls = as-lines (S.Serving.at-the-cap Q reserving C hs) in (all-new ls ≡ 0) × (pages-told ls ≡ 0)
      none-later C []                            = refl , refl
      none-later C ((n , held q first T z) ∷ hs) = by (S.Serving.settled Q reserving q first T C z)
        where
        by : (g : G.Guarded _) → let ls = as-lines (S.Serving.then-on Q reserving n q first hs g) in (all-new ls ≡ 0) × (pages-told ls ≡ 0)
        by (_ G.charging _ leaving client _ C _) = none-later C hs

      Goal : (C T : Nat) → List Nat → List (Line Q) → Set
      Goal C T ns ls = Got C T ns (all-new ls) (pages-told ls)

      by-commands : (d : S.Desk Q) → let ls = closing (passed (S.passed D.out-of-commands)) d in (all-new ls ≡ 0) × (pages-told ls ≡ 0)
      by-commands (D.desk C _ _ _ hs with-pages _) = none-later C hs
      by-room : (d : S.Desk Q) → let ls = closing Room.out-of-room d in (all-new ls ≡ 0) × (pages-told ls ≡ 0)
      by-room (D.desk C _ _ _ hs with-pages _) = none-later C hs

    from-pages : (ns : List Nat) (m C P I S R T : Nat) (h : Store) (x : SessionIn h Answer) → At first t h T x → total ns ≤ P
               → Goal C T ns (serve m (pages-of Q 0 (pages-for ns)) (alone Q q first C P I S T h x with-room R))
    from-pages []       zero    C P I S R T h x a p = refl , refl
    from-pages []       (suc m) C P I S R T h x a p = refl , refl
    from-pages (n ∷ ns) zero    C P I S R T h x a p = stops (n ∷ ns) (by-commands (alone Q q first C P I S T h x))
    from-pages (n ∷ ns) (suc m) C P I S R T h x a p = by (R < length notice + owed (table-of Q d))
      where
      d  = alone Q q first C P I S T h x
      r  = whole n
      u  = used-by r (after T)
      k  = if-paged Q 0 (pages-for ns)
      g  = page-is Q q first r C P I S T h x a (≤-trans n (n + total ns) P (up-to n (total ns)) p)
      x′ = fst g
      d′ = alone Q q first C (P - u) I S (T + u) h x′
      Fine : Served → Set
      Fine z = Goal C T (n ∷ ns) (serve-then m k z)

      left : total ns ≤ P - u
      left = Numbers.rest-covered u (total ns) P (≤-trans (u + total ns) (n + total ns) P (on-right (total ns) {u} {n} (Reach.used-most Q refuse-it wire notice full q first r (after T))) p)

      -- The page is made, and its reply is sent or not.
      goes : (old : S.Desk Q) → T ≤ C → Fine (taken (just old) R (Inner.serve-one (tell 0 (page r)) d))
      goes old c = subst (λ s → Fine (taken (just old) R s)) (sym (snd (snd g))) (if-short (R < length (wire o) + owed (table-of Q d′)))
        where
        o = saying Q q first r T (after T)
        if-short : (b : Bool) → Fine (settle b (just old) R (seen o replaying 0 adding u reading 0 leaving d′))
        if-short true  = inr (c , (0 , (0 , (refl , (tt , stops ns (refl , refl))))))
        if-short false = inr (c , (all-new ls , (pages-told ls , (refl , (≤-refl (suc (pages-told ls)) , next)))))
          where
          ls = serve m (pages-of Q 0 (pages-for ns)) (d′ with-room (R - length (wire o)))
          next : Goal C (T + u) ns ls
          next = from-pages ns m C (P - u) I S (R - length (wire o)) (T + u) h x′ (fst (snd g)) left

      served : (b : Bool) → (C < T) ≡ b → Fine (page-with (way-back 0 d) refuse-it 0 r d R)
      served true  e rewrite e = if-short (R < length (wire (S.passed (D.told (G.declined T C)))) + owed (table-of Q d))
        where
        if-short : (b : Bool) → Fine (settle b (just d) R (declined T C d))
        if-short true  = stops (n ∷ ns) (refl , refl)
        if-short false = stops (n ∷ ns) (refl , refl)
      served false e rewrite e = with-way (Inner.serve-one (tell 0 (move-to h)) d)
        where
        with-way : (z : S.Served Q) → Fine (page-with (set-aside z) refuse-it 0 r d R)
        with-way (seen _ replaying _ adding _ reading _ leaving (D.desk C′ I′ S′ N′ hs with-pages P′)) = goes (D.desk C′ I′ S′ N′ hs with-pages P′) (isn't-below C T e)

      by : (closed : Bool) → Fine (unless′ closed (tell 0 (page r)) d R)
      by true  = stops (n ∷ ns) (by-room d)
      by false = served (C < T) refl

    --------------------------------------------------------------------
    -- From the text. This follows CA33M.Reach.from-text.

    from-text : (ns : List Nat) (b : Budget) (limit T : Nat) (h : Store) → T ≤ N → total ns ≤ Budget.allowance b
              → Goal (Budget.credit b - T) T ns (Desks.at-desk Q refuse-it wire notice full b (going-on Q limit q h (text Q q first T) (pages-for ns)))
    from-text ns (budget C P R I S m) limit T h v p = subst Aim (sym (as-scanned Q refuse-it wire notice full m C P R I S k)) (starts (R < for-end))
      where
      rs = pages-for ns
      k  = going-on Q limit q h (text Q q first T) rs
      Aim : List (Line Q) → Set
      Aim = Goal (C - T) T ns

      replays : (m′ I′ S′ R′ : Nat) → T ≤ C → Aim (serve m′ (ask (tell 0 (work T)) (if-there Q 0 rs)) (fresh Q q first C P I′ S′ T h with-room R′))
      replays zero     I′ S′ R′ c = stops ns (by-commands (fresh Q q first C P I′ S′ T h))
      replays (suc m″) I′ S′ R′ c = by (R′ < length notice + owed (table-of Q d))
        where
        d = fresh Q q first C P I′ S′ T h
        g = replay-is Q q first C P I′ S′ T h v c
        Fine : Served → Set
        Fine z = Aim (serve-then m″ (if-there Q 0 rs) z)
        d′ = alone Q q first (C - T) P I′ S′ T h (fst g)
        if-short : (b : Bool) → Fine (settle b nothing R′ (seen S.passed (D.told (G.passed there)) replaying T adding 0 reading 0 leaving d′))
        if-short true  = stops ns (refl , refl)
        if-short false = from-pages ns m″ (C - T) P I′ S′ _ T h (fst g) (fst (snd g)) p
        by : (closed : Bool) → Fine (unless′ closed (tell 0 (work T)) d R′)
        by true  = stops ns (by-room d)
        by false = subst (λ s → Fine (taken nothing R′ s)) (sym (snd (snd g))) (if-short (R′ < length (wire (S.passed (D.told (G.passed there)))) + owed (table-of Q d′)))

      module _ (m′ : Nat) (d₀ : S.Desk Q) where
        Fine : Served → Set
        Fine z = Aim (serve-then m′ (if-opened Q rs) z)

        said-no : (o : S.Seen Q) (i : Nat) (d : S.Desk Q) → if-opened Q rs (passed o) ≡ done → is-page {Q} (passed o) ≡ 0 → Fine (taken (just d₀) R (seen o replaying 0 adding 0 reading i leaving d))
        said-no o i d e j = if-short (R < length (wire o) + owed (table-of Q d))
          where
          if-short : (b : Bool) → Fine (settle b (just d₀) R (seen o replaying 0 adding 0 reading i leaving d))
          if-short true  = stops ns (refl , refl)
          if-short false = subst (λ c → Aim ((passed o , (0 , (0 , i))) ∷ serve m′ c (d with-room (R - length (wire o))))) (sym e) (stops ns (refl , trans (+-zero (is-page {Q} (passed o))) j))

        said-yes : (S′ i : Nat) → T ≤ C → Fine (taken (just d₀) R (seen S.passed (D.opened 0 T) replaying 0 adding 0 reading i leaving fresh Q q first C P (I - i) S′ T h))
        said-yes S′ i c = if-short (R < length (wire (S.passed (D.opened 0 T))) + owed (table-of Q (fresh Q q first C P (I - i) S′ T h)))
          where
          if-short : (b : Bool) → Fine (settle b (just d₀) R (seen S.passed (D.opened 0 T) replaying 0 adding 0 reading i leaving fresh Q q first C P (I - i) S′ T h))
          if-short true  = stops ns (refl , refl)
          if-short false = replays m′ (I - i) S′ (R - length (wire (S.passed (D.opened 0 T)))) c

        opens : (S : Nat) → Fine (taken (just d₀) R (Inner.serve-one (open-text limit as-stored q h (text Q q first T)) (S.opening-desk Q C P I S)))
        opens zero    = said-no (S.passed D.no-slot) _ _ refl refl
        opens (suc S) = readable (within (smaller limit I) (text Q q first T)) refl
          where
          readable : (b : Bool) → within (smaller limit I) (text Q q first T) ≡ b → Fine (taken (just d₀) R (Inner.serve-one (open-text limit as-stored q h (text Q q first T)) (S.opening-desk Q C P I (suc S))))
          readable true  w = funded (C < T) refl
            where
            funded : (b : Bool) → (C < T) ≡ b → Fine (taken (just d₀) R (Inner.serve-one (open-text limit as-stored q h (text Q q first T)) (S.opening-desk Q C P I (suc S))))
            funded true  e = subst (λ s → Fine (taken (just d₀) R s)) (sym (unpaid-is Q q first limit C P I S T h w (is-below C T e))) (said-no (S.passed (D.unfunded T C)) _ _ refl refl)
            funded false e = subst (λ s → Fine (taken (just d₀) R s)) (sym (opening-is Q q first limit C P I S T h w (isn't-below C T e))) (said-yes S _ (isn't-below C T e))
          readable false w rewrite w with I < limit
          ... | true  = said-no (S.passed D.out-of-input) _ _ refl refl
          ... | false = said-no (S.passed (D.refused _)) _ _ refl refl

      commands : (m′ : Nat) → Aim (serve m′ k (S.opening-desk Q C P I S with-room R))
      commands zero     = stops ns (by-commands (S.opening-desk Q C P I S))
      commands (suc m′) = by (R < length notice + for-end)
        where
        by : (closed : Bool) → Aim (serve-then m′ (if-opened Q rs) (unless′ closed (open-text limit as-stored q h (text Q q first T)) (S.opening-desk Q C P I S) R))
        by true  = stops ns (by-room (S.opening-desk Q C P I S))
        by false = opens m′ (S.opening-desk Q C P I S) S

      starts : Bool → Aim (all-lines m k (start C P R I S))
      starts _ with R < for-end
      ... | false = commands m
      ... | true with R < length notice
      ...   | true  = stops ns (refl , refl)
      ...   | false = stops ns (refl , refl)

    --------------------------------------------------------------------
    -- What the pages needed

    private
      page-goes : (T n : Nat) → T ≤ N → let u = used-by (whole n) (after T) in (T + u ≤ N) × ((T + u ≡ T + n) ⊎ (T + u ≡ N))
      page-goes T n v = by (Reach.one-page Q refuse-it wire notice full q first T n v)
        where
        by : _ → _
        by (Reach.reached _ i e) = i , e

      used-most : (n T : Nat) → used-by (whole n) (after T) ≤ n
      used-most n T = Reach.used-most Q refuse-it wire notice full q first (whole n) (after T)

    in-search : {C T a k : Nat} (ns : List Nat) → T ≤ N → Got C T ns a k → T + a ≤ N
    in-search {T = T} []       v (refl , _)       = subst (_≤ N) (sym (+-zero T)) v
    in-search {T = T} (n ∷ ns) v (inl (refl , _)) = subst (_≤ N) (sym (+-zero T)) v
    in-search {T = T} (n ∷ ns) v (inr (_ , (a , (_ , (refl , (_ , g)))))) = subst (_≤ N) (assoc T u a) (in-search ns (fst (page-goes T n v)) g)
      where u = used-by (whole n) (after T)

    -- ms are any first pages of the schedule.
    began : {C T a k : Nat} (ms ns : List Nat) → T ≤ N → Got C T (ms ++ ns) a k → suc (total ms) ≤ a → T + total ms ≤ C
    began         []       []       v (refl , _)       ()
    began         []       (_ ∷ _) v (inl (refl , _)) ()
    began {C} {T} []       (_ ∷ _) v (inr (c , _))    p  = subst (_≤ C) (sym (+-zero T)) c
    began         (m ∷ ms) ns       v (inl (refl , _)) ()
    began {C} {T} (m ∷ ms) ns       v (inr (c , (a , (_ , (refl , (_ , g)))))) p = by (page-goes T m v)
      where
      u = used-by (whole m) (after T)
      more-than : suc (total ms) ≤ a
      more-than = off-left m (subst (_≤ m + a) (sym (suc-in m (total ms))) (≤-trans (suc (m + total ms)) (u + a) (m + a) p (on-right a {u} {m} (used-most m T))))
        where
        suc-in : (a b : Nat) → a + suc b ≡ suc (a + b)
        suc-in zero    b = refl
        suc-in (suc a) b = cong suc (suc-in a b)
      by : (T + u ≤ N) × ((T + u ≡ T + m) ⊎ (T + u ≡ N)) → T + (m + total ms) ≤ C
      by (l , inl e) = subst (_≤ C) (trans (cong (_+ total ms) e) (assoc T m (total ms))) (began ms ns l g more-than)
      by (l , inr e) = ⊥-elim (one-too-many (T + u) (≤-trans (suc (T + u)) ((T + u) + a) (T + u) (beyond a more-than) (subst ((T + u) + a ≤_) (sym e) (in-search (ms ++ ns) l g))))
        where
        beyond : (a : Nat) → suc (total ms) ≤ a → suc (T + u) ≤ (T + u) + a
        beyond zero    ()
        beyond (suc a) _ = subst (suc (T + u) ≤_) (sym (trans (comm (T + u) (suc a)) (cong suc (comm a (T + u))))) (up-to (T + u) a)

    all-told : {C T a k : Nat} (n : Nat) (ns : List Nat) → T ≤ N → Got C T (n ∷ ns) a k → suc (length ns) ≤ k → smaller (T + before (n ∷ ns)) N ≤ C
    all-told n ns v (inl (_ , refl)) ()
    all-told {C} {T} n []       v (inr (c , _)) p = ≤-trans (smaller (T + 0) N) T C (subst (smaller (T + 0) N ≤_) (+-zero T) (fst (smaller-of (T + 0) N))) c
    all-told {C} {T} {k = j} n (m ∷ ns) v (inr (_ , (_ , (k , (_ , (l , g)))))) p = by (page-goes T n v)
      where
      u = used-by (whole n) (after T)
      rest = before (m ∷ ns)
      by : (T + u ≤ N) × ((T + u ≡ T + n) ⊎ (T + u ≡ N)) → smaller (T + (n + rest)) N ≤ C
      by (i , e) = go e (all-told m ns i g (≤-trans (suc (suc (length ns))) j (suc k) p l))
        where
        go : (T + u ≡ T + n) ⊎ (T + u ≡ N) → smaller ((T + u) + rest) N ≤ C → smaller (T + (n + rest)) N ≤ C
        go (inl e) = subst (λ x → smaller x N ≤ C) (trans (cong (_+ rest) e) (assoc T n rest))
        go (inr e) q = ≤-trans (smaller (T + (n + rest)) N) N C (snd (smaller-of (T + (n + rest)) N))
          (≤-trans N (smaller ((T + u) + rest) N) C (smaller-most ((T + u) + rest) N N (subst (_≤ (T + u) + rest) e (up-to (T + u) rest)) (≤-refl N)) q)

    -- The same number is enough: no page begins after it.
    is-reserved : (n : Nat) (ns : List Nat) (T : Nat) → T ≤ N → reserve Q refuse-it wire notice full q first (pages-for (n ∷ ns)) T (after T) ≤ smaller (T + before (n ∷ ns)) N
    is-reserved n []       T v = larger-least T 0 (smaller (T + 0) N) (smaller-most (T + 0) N T (up-to T 0) v) tt
    is-reserved n (m ∷ ns) T v = larger-least T (Reserve (after′ T)) (smaller (T + (n + rest)) N) (smaller-most (T + (n + rest)) N T (up-to T (n + rest)) v)
      (subst (λ y → Reserve y ≤ smaller (T + (n + rest)) N) (left-later Q q first T (whole n)) (≤-trans (Reserve (after (T + u))) (smaller ((T + u) + rest) N) (smaller (T + (n + rest)) N)
        (is-reserved m ns (T + u) (fst (page-goes T n v)))
        (smaller-most (T + (n + rest)) N (smaller ((T + u) + rest) N)
          (≤-trans (smaller ((T + u) + rest) N) ((T + u) + rest) (T + (n + rest)) (fst (smaller-of ((T + u) + rest) N)) (subst (_≤ T + (n + rest)) (sym (assoc T u rest)) (on-left T {u + rest} {n + rest} (on-right rest {u} {n} (used-most n T)))))
          (snd (smaller-of ((T + u) + rest) N)))))
      where
      u    = used-by (whole n) (after T)
      rest = before (m ∷ ns)
      Reserve : Session Answer → Nat
      Reserve = reserve Q refuse-it wire notice full q first (pages-for (m ∷ ns)) (T + u)
      after′ : Nat → Session Answer
      after′ T = snd (more (whole n) (after T))
