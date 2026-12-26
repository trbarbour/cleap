{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24I: for every plan, fuel, earlier decisions and finite schedule, the session
-- replies what the search's outcome says: each page goes on where the last one ended, and
-- the status is that of the whole search, whenever it is asked for.
module CA24I.Right where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime
open import CA13H.Language using (Val)
open import CA13H.Store using (Store)
open import CA13H.Enumerate using (listed ; listed?)
open import CA14C.Program using (map)
open import CA14C.Contract using (≤-or-more ; at-fuel)
open import CA15A.Translate using (row)
open import CA18D.Word using (need)
open import CA19B.Told using (solved)
open import CA19B.Plan
open import CA19B.Exact using (exact-plan)
open import CA23G.Cursor
open import CA23G.Reader using (read ; ends)
open import CA23G.Right using (read-search ; ends-right)
open import CA24I.Session

------------------------------------------------------------------------
-- 1. The specification: a schedule against an outcome that is there as a whole

expected : {A : Set} → List A → Status → List Request → List (Reply A)
expected xs s []                = []
expected xs s (a-page q ∷ rs)   = these (firsts q xs) ∷ expected (without q xs) s rs
expected xs s (the-status ∷ rs) = it-is s ∷ expected xs s rs

private
  both-cut : (s t : Status) → both s (both cut t) ≡ cut
  both-cut exhausted t = refl
  both-cut cut       t = refl

  ++-assoc : {A : Set} (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
  ++-assoc []       ys zs = refl
  ++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

module _ {A : Set} (f : Nat) (δ : Decisions) where

  ----------------------------------------------------------------------
  -- 2. The price of a block says what its outcome is.

  rows-of : (β : Branch A) → Decisions → List A
  rows-of β ε = map (result β) (solved (width β) ε (keys β) (guards β))

  meant : Branch A → Judged → Outcome A
  meant β passed   = none
  meant β unpaid   = outcome [] cut
  meant β (paid ε) = outcome (rows-of β ε) exhausted

  judged-means : (β : Branch A) → observed f δ β ≡ meant β (judged f δ β)
  judged-means β = into (enter δ (route β))
    where
    into : (e : Entry) → entered e f (width β) (keys β) (guards β) (result β) ≡ meant β (judged-at f δ β e)
    into nothing        = refl
    into (just (t , ε)) = by (≤-or-more (t + need (width β) ε (keys β)) f)
      where
      by : (c : (t + need (width β) ε (keys β) ≤ f) ⊎ (suc f ≤ t + need (width β) ε (keys β)))
         → at-fuel {n = t + need (width β) ε (keys β)} {f} c (rows-of β ε) ≡ meant β (charged {A} f δ (t + need (width β) ε (keys β)) ε c)
      by (inl _) = refl
      by (inr _) = refl

  ----------------------------------------------------------------------
  -- 3. What a session has left: these answers, and this status of the whole

  ready-rows : List (Ready {A}) → List A
  ready-rows []               = []
  ready-rows (ready β ε ∷ rs) = rows-of β ε ++ ready-rows rs

  still : List (Ready {A}) → List (Branch A) → List A
  still rs βs = ready-rows rs ++ answers (all-observed f δ βs)

  whole : Status → List (Branch A) → Status
  whole s βs = both s (status (all-observed f δ βs))

  Here : Place {A} → List A → Set
  Here before     ys = ys ≡ []
  Here (on β σ ρ) ys = Σ (List (Val (width β))) λ ρs → Gives itself (next-in (width β) σ) (next-in (width β) σ ρ) ρs × (ys ≡ map (result β) (map (row (width β)) ρs))

  Has : Session {A} → List A → Status → Set
  Has (session p s rs βs) xs t = (whole s βs ≡ t) × Σ (List A) λ ys → Here p ys × (ys ++ still rs βs ≡ xs)

  Steps : Next {A} → List A → Status → Set
  Steps (gone S)   xs t = (xs ≡ []) × Has S [] t
  Steps (gave x S) xs t = Σ (List A) λ ys → (xs ≡ x ∷ ys) × Has S ys t

  ----------------------------------------------------------------------
  -- 4. The next answer

  start-right : (β : Branch A) (σ : Store (width β)) (s : Status) (rs : List Ready) (βs : List (Branch A)) (t : Status) → whole s βs ≡ t
              → Steps (start-at f δ β σ s rs βs) (map (result β) (map (row (width β)) (listed (width β) σ)) ++ still rs βs) t
  start-right β σ s rs βs t w = by (first-in (width β) σ) (listed (width β) σ) (gives-listed (width β) σ)
    where
    or-else : Val (width β) → Maybe (Val (width β)) → Val (width β)
    or-else ρ nothing  = ρ
    or-else _ (just ρ) = ρ
    by : (ρ : Val (width β)) (ρs : List (Val (width β))) → Gives itself (next-in (width β) σ) (just ρ) ρs
       → Steps (from-row f δ β σ s rs βs ρ) (map (result β) (map (row (width β)) ρs) ++ still rs βs) t
    by ρ []        ()
    by ρ (ρ′ ∷ ρs) (ρ″ , e , same , g) = on-row ρ″ ρ′ (cong (or-else ρ) e) same g
      where
      on-row : (ρ″ ρ′ : Val (width β)) → ρ ≡ ρ″ → ρ″ ≡ ρ′ → Gives itself (next-in (width β) σ) (next-in (width β) σ ρ″) ρs
             → Steps (from-row f δ β σ s rs βs ρ) (map (result β) (map (row (width β)) (ρ′ ∷ ρs)) ++ still rs βs) t
      on-row _ _ refl refl g = _ , refl , w , _ , (ρs , g , refl) , refl

  seek-right : (s : Status) (βs : List (Branch A)) (t : Status) → whole s βs ≡ t → Steps (seek f δ s βs) (answers (all-observed f δ βs)) t
  seek-right s []       t w = refl , w , [] , refl , refl
  seek-right s (β ∷ βs) t w = by (judged f δ β) (judged-means β)
    where
    by : (j : Judged) → observed f δ β ≡ meant β j → Steps (judge f δ β j s βs) (answers (all-observed f δ (β ∷ βs))) t
    by passed   e rewrite e = seek-right s βs t w
    by unpaid   e rewrite e = seek-right cut βs t (trans (sym (both-cut s (status (all-observed f δ βs)))) w)
    by (paid ε) e rewrite e = open-it (solve β ε)
      where
      open-it : (r : Maybe (Store (width β))) → Steps (opened f δ β r s βs) (map (result β) (map (row (width β)) (listed? (width β) r)) ++ answers (all-observed f δ βs)) t
      open-it nothing  = seek-right s βs t w
      open-it (just σ) = start-right β σ s [] βs t w

  ready-right : (s : Status) (rs : List Ready) (βs : List (Branch A)) (t : Status) → whole s βs ≡ t → Steps (seek-ready f δ s rs βs) (still rs βs) t
  ready-right s []               βs t w = seek-right s βs t w
  ready-right s (ready β ε ∷ rs) βs t w = subst (λ xs → Steps (seek-ready f δ s (ready β ε ∷ rs) βs) xs t) (sym (++-assoc (rows-of β ε) (ready-rows rs) _)) (open-it (solve β ε))
    where
    open-it : (r : Maybe (Store (width β))) → Steps (opened-ready f δ β r s rs βs) (map (result β) (map (row (width β)) (listed? (width β) r)) ++ still rs βs) t
    open-it nothing  = ready-right s rs βs t w
    open-it (just σ) = start-right β σ s rs βs t w

  next-right : (S : Session) (xs : List A) (t : Status) → Has S xs t → Steps (next f δ S) xs t
  next-right (session before     s rs βs) xs t (w , _ , refl , refl) = ready-right s rs βs t w
  next-right (session (on β σ ρ) s rs βs) xs t (w , _ , (ρs , g , refl) , refl) = by (next-in (width β) σ ρ) ρs g
    where
    by : (m : Maybe (Val (width β))) (ρs : List (Val (width β))) → Gives itself (next-in (width β) σ) m ρs
       → Steps (moved f δ β σ m s rs βs) (map (result β) (map (row (width β)) ρs) ++ still rs βs) t
    by m []        refl                   = ready-right s rs βs t w
    by m (ρ′ ∷ ρs) (_ , refl , refl , g) = _ , refl , w , _ , (ρs , g , refl) , refl

  ----------------------------------------------------------------------
  -- 5. The two requests, and any schedule

  page-right : (q : Nat) (S : Session) (xs : List A) (t : Status) → Has S xs t
             → (fst (page f δ q S) ≡ firsts q xs) × Has (snd (page f δ q S)) (without q xs) t
  page-right zero    S xs t h = refl , h
  page-right (suc q) S xs t h = by (next f δ S) (next-right S xs t h)
    where
    by : (n : Next) → Steps n xs t → (fst (behind f δ q n) ≡ firsts (suc q) xs) × Has (snd (behind f δ q n)) (without (suc q) xs) t
    by (gone S′)   (refl , h′)     = refl , h′
    by (gave x S′) (ys , refl , h′) = cong (x ∷_) (fst (page-right q S′ ys t h′)) , snd (page-right q S′ ys t h′)

  private
    Prices : Outcome A → Priced {A} → Set
    Prices o (priced s rs βs) = (whole s βs ≡ status o) × (still rs βs ≡ answers o) × (whole s βs ≡ s)

    prices-right : (βs : List (Branch A)) → Prices (all-observed f δ βs) (price-on f δ βs)
    prices-right []       = refl , refl , refl
    prices-right (β ∷ βs) = subst (λ o → Prices (join o (all-observed f δ βs)) (add f δ β (judged f δ β) βs)) (sym (judged-means β)) (by (judged f δ β))
      where
      kept : (ε : Decisions) (p : Priced) → Prices (all-observed f δ βs) p → Prices (join (meant β (paid ε)) (all-observed f δ βs)) (keep (ready β ε) p)
      kept ε (priced s rs βs′) (w , l , e) = w , trans (++-assoc (rows-of β ε) (ready-rows rs) _) (cong (rows-of β ε ++_) l) , e
      by : (j : Judged) → Prices (join (meant β j) (all-observed f δ βs)) (add f δ β j βs)
      by passed   = prices-right βs
      by unpaid   = refl , refl , refl
      by (paid ε) = kept ε (price-on f δ βs) (prices-right βs)

    ready-++ : (rs rs′ : List Ready) → ready-rows (rs ++ rs′) ≡ ready-rows rs ++ ready-rows rs′
    ready-++ []               rs′ = refl
    ready-++ (ready β ε ∷ rs) rs′ = trans (cong (rows-of β ε ++_) (ready-++ rs rs′)) (sym (++-assoc (rows-of β ε) (ready-rows rs) (ready-rows rs′)))

  status-right : (S : Session) (xs : List A) (t : Status) → Has S xs t → (fst (ask-status f δ S) ≡ t) × Has (snd (ask-status f δ S)) xs t
  status-right (session p cut       rs βs)       xs t h@(w , _) = w , h
  status-right (session p exhausted rs [])       xs t h@(w , _) = w , h
  status-right (session p exhausted rs (β ∷ βs)) xs t (w , ys , h , l) = by (price-on f δ (β ∷ βs)) (prices-right (β ∷ βs))
    where
    by : (q : Priced) → Prices (all-observed f δ (β ∷ βs)) q → (fst (settled f δ p rs q) ≡ t) × Has (snd (settled f δ p rs q)) xs t
    by (priced s rs′ βs′) (w′ , l′ , e) = trans (sym e) (trans w′ w) , trans w′ w , ys , h , trans (cong (ys ++_) same) l
      where
      same : still (rs ++ rs′) βs′ ≡ still rs (β ∷ βs)
      same = trans (cong (_++ answers (all-observed f δ βs′)) (ready-++ rs rs′)) (trans (++-assoc (ready-rows rs) (ready-rows rs′) _) (cong (ready-rows rs ++_) l′))

  replies-right : (rs : List Request) (S : Session) (xs : List A) (t : Status) → Has S xs t → replies f δ rs S ≡ expected xs t rs
  replies-right []                S xs t h = refl
  replies-right (a-page q ∷ rs)   S xs t h = two (cong these (fst (page-right q S xs t h))) (replies-right rs (snd (page f δ q S)) (without q xs) t (snd (page-right q S xs t h)))
    where
    two : {x y : Reply A} {xs ys : List (Reply A)} → x ≡ y → xs ≡ ys → x ∷ xs ≡ y ∷ ys
    two refl refl = refl
  replies-right (the-status ∷ rs) S xs t h = two (cong it-is (fst (status-right S xs t h))) (replies-right rs (snd (ask-status f δ S)) xs t (snd (status-right S xs t h)))
    where
    two : {x y : Reply A} {xs ys : List (Reply A)} → x ≡ y → xs ≡ ys → x ∷ xs ≡ y ∷ ys
    two refl refl = refl

  -- After the status was told, the question changes nothing in the session.
  asked-once : (S : Session) → ask-status f δ (snd (ask-status f δ S)) ≡ (fst (ask-status f δ S) , snd (ask-status f δ S))
  asked-once (session p cut       rs βs)       = refl
  asked-once (session p exhausted rs [])       = refl
  asked-once (session p exhausted rs (β ∷ βs)) = by (price-on f δ (β ∷ βs)) (ends-at (β ∷ βs))
    where
    -- Pricing ends at a block that isn't paid, or when no block is left.
    At-an-end : Priced {A} → Set
    At-an-end (priced cut       rs βs)      = ⊤
    At-an-end (priced exhausted rs [])      = ⊤
    At-an-end (priced exhausted rs (_ ∷ _)) = ⊥
    kept : (r : Ready) (q : Priced) → At-an-end q → At-an-end (keep r q)
    kept r (priced cut       rs βs) h = tt
    kept r (priced exhausted rs []) h = tt
    ends-at : (βs : List (Branch A)) → At-an-end (price-on f δ βs)
    ends-at []       = tt
    ends-at (β ∷ βs) = at-β (judged f δ β)
      where
      at-β : (j : Judged) → At-an-end (add f δ β j βs)
      at-β passed   = ends-at βs
      at-β unpaid   = tt
      at-β (paid ε) = kept (ready β ε) (price-on f δ βs) (ends-at βs)
    by : (q : Priced) → At-an-end q → ask-status f δ (snd (settled f δ p rs q)) ≡ settled f δ p rs q
    by (priced cut       rs′ βs) h = refl
    by (priced exhausted rs′ []) h = refl

------------------------------------------------------------------------
-- 6. For the user: any plan, any schedule

module _ {A : Set} (f : Nat) (δ : Decisions) (p : Plan A) where

  opens-right : Has f δ (open-session p) (answers (from-store f δ p)) (status (from-store f δ p))
  opens-right = refl , [] , refl , refl

  served-store : (rs : List Request) → served f δ p rs ≡ expected (answers (from-store f δ p)) (status (from-store f δ p)) rs
  served-store rs = replies-right f δ rs (open-session p) _ _ opens-right

  served-search : (rs : List Request) → served f δ p rs ≡ expected (answers (search f δ (tree p))) (status (search f δ (tree p))) rs
  served-search rs = trans (served-store rs) (cong (λ o → expected (answers o) (status o) rs) (sym (exact-plan p f δ)))

  -- The first page is CA23G's, and so is the status.
  first-page : (q : Nat) → fst (page f δ q (open-session p)) ≡ read f δ p q
  first-page q = trans (fst (page-right f δ q (open-session p) _ _ opens-right)) (trans (cong (λ o → firsts q (answers o)) (sym (exact-plan p f δ))) (sym (read-search f δ p q)))

  same-status : fst (ask-status f δ (open-session p)) ≡ ends f δ p
  same-status = trans (fst (status-right f δ (open-session p) _ _ opens-right)) (trans (cong status (sym (exact-plan p f δ))) (sym (ends-right f δ p)))
