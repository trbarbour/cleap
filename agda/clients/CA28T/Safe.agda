{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28T: whatever arrives, in whatever order and however often, the rows after all
-- insertions are exactly the answers of CA23N's generated search under the last limit that
-- was accepted, and the status is the one there. The assumption is that every patch is
-- right about its own labels. A client that asks again needs at most two tries.
module CA28T.Safe where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (answers; status; Status; cut; exhausted; _≤_; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic hiding (at)
open import CA19H.Rule using (rule)
open import CA23N.Query using (result)
open import CA24H.Even using (Paid; none; ends; whole; paid; listed)
open import CA24H.Right using (answers-right; status-right)
open import CA27L.Insert using (Edit; insert; apply; edit; nothing-new)
open import CA27L.Right using (_≼_; same-slice; from-none; to-whole; paid-grows; Occurs; occurs; edit-right)
open import CA28T.Accept

private
  Row : Set
  Row = Nat × Nat

  both : (d e : Bool) → choose d e false ≡ true → (d ≡ true) × (e ≡ true)
  both true  e h = refl , h
  both false e ()

  both-ways : (m n : Nat) → m ≤ n → n ≤ m → m ≡ n
  both-ways zero    zero    l k = refl
  both-ways zero    (suc n) l ()
  both-ways (suc m) zero    ()
  both-ways (suc m) (suc n) l k = cong suc (both-ways m n l k)

  equal-right : (m n : Nat) → equal m n ≡ true → m ≡ n
  equal-right m n h = by (both (m ≤ᵇ n) (n ≤ᵇ m) h)
    where
    by : ((m ≤ᵇ n) ≡ true) × ((n ≤ᵇ m) ≡ true) → m ≡ n
    by (e , e′) = both-ways m n (subst (Means m n) e (tested m n)) (subst (Means n m) e′ (tested n m))

  equal-self : (n : Nat) → equal n n ≡ true
  equal-self n = trans (cong (λ d → choose d (n ≤ᵇ n) false) (test-true n n (≤-refl n))) (test-true n n (≤-refl n))

  rows-right : (vs ws : List Row) → same-rows vs ws ≡ true → vs ≡ ws
  rows-right []             []             h = refl
  rows-right []             (_ ∷ _)        ()
  rows-right (_ ∷ _)        []             ()
  rows-right ((x , y) ∷ vs) ((u , v) ∷ ws) h = by (both (equal x u) _ h)
    where
    by : (equal x u ≡ true) × (choose (equal y v) (same-rows vs ws) false ≡ true) → (x , y) ∷ vs ≡ (u , v) ∷ ws
    by (e , h′) = on (both (equal y v) _ h′)
      where
      on : (equal y v ≡ true) × (same-rows vs ws ≡ true) → (x , y) ∷ vs ≡ (u , v) ∷ ws
      on (e′ , e″) = trans (cong (λ x → (x , y) ∷ vs) (equal-right x u e)) (trans (cong (λ y → (u , y) ∷ vs) (equal-right y v e′)) (cong ((u , v) ∷_) (rows-right vs ws e″)))

same-right : (q q′ : Query) → same q q′ ≡ true → q ≡ q′
same-right (adding t b c) (adding t′ b′ c′) h = by (both (equal t t′) _ h)
  where
  by : ((equal t t′) ≡ true) × (choose (equal b b′) (equal c c′) false ≡ true) → adding t b c ≡ adding t′ b′ c′
  by (e , h′) = on (both (equal b b′) _ h′)
    where
    on : ((equal b b′) ≡ true) × ((equal c c′) ≡ true) → adding t b c ≡ adding t′ b′ c′
    on (e′ , e″) = trans (cong (λ t → adding t b c) (equal-right t t′ e)) (trans (cong (λ b → adding t′ b c) (equal-right b b′ e′)) (cong (adding t′ b′) (equal-right c c′ e″)))

same-self : (q : Query) → same q q ≡ true
same-self (adding t b c) = trans (cong (λ d → choose d (choose (equal b b) (equal c c) false) false) (equal-self t)) (trans (cong (λ d → choose d (equal c c) false) (equal-self b)) (equal-self c))

slice-right : (p r : Paid) → same-slice? p r ≡ true → p ≡ r
slice-right none  none  h = refl
slice-right ends  ends  h = refl
slice-right whole whole h = refl
slice-right none  ends  ()
slice-right none  whole ()
slice-right ends  none  ()
slice-right ends  whole ()
slice-right whole none  ()
slice-right whole ends  ()

slice-self : (p : Paid) → same-slice? p p ≡ true
slice-self none  = refl
slice-self ends  = refl
slice-self whole = refl

------------------------------------------------------------------------
-- What is true at a limit

-- The answers of the generated search, and its status, under every limit below k
slice-at : Query → Nat → Paid
slice-at (adding t b c) zero    = none
slice-at (adding t b c) (suc f) = paid t b c f

rows-at : Query → Nat → List Row
rows-at (adding t b c) zero    = []
rows-at (adding t b c) (suc f) = answers (result t b c f)

end-at : Query → Nat → Status
end-at (adding t b c) zero    = cut
end-at (adding t b c) (suc f) = status (result t b c f)

-- A patch is right about its labels: from the slice `base` this insertion leads to the slice
-- under `limit`, and `end` is the status there. Query, base and limit may be any. So every
-- patch that a right server ever sent to anyone is honest.
Honest : Message → Set
Honest (patch (adding t b c) base new limit e s) = (new ≡ paid t b c limit) × ((e ≡ edit base new t b c) × (s ≡ status (result t b c limit)))

AllHonest : List Message → Set
AllHonest []       = ⊤
AllHonest (r ∷ rs) = Honest r × AllHonest rs

-- The network's part: it delivers nothing that wasn't sent. It may lose, repeat and reorder.
Delivered : List Message → List Message → Set
Delivered sent []       = ⊤
Delivered sent (r ∷ rs) = (r ∈ sent) × Delivered sent rs

arrives : (sent rs : List Message) → ((r : Message) → r ∈ sent → Honest r) → Delivered sent rs → AllHonest rs
arrives sent []       h _        = tt
arrives sent (r ∷ rs) h (i , is) = h r i , arrives sent rs h is

serve-honest : (q : Query) (base : Paid) (limit : Nat) → Honest (serve q base limit)
serve-honest (adding t b c) base limit = refl , refl , sym (status-right t b c limit)

Valid : Query → Held → Set
Valid q (held p k s) = (p ≡ slice-at q k) × (s ≡ end-at q k)

start-valid : (q : Query) → Valid q nothing-yet
start-valid (adding t b c) = refl , refl

-- What one patch does to a valid client
Good : Query → Held → Step → Set
Good q m (step m′ d e) = Valid q m′ × ((known m ≤ known m′) × (apply e (rows-at q (known m)) ≡ rows-at q (known m′)))

private
  Said : Query → Held → (base new : Paid) → Nat → Edit → Status → Set
  Said (adding t b c) (held p k z) base new limit e s = (new ≡ paid t b c limit) × ((e ≡ edit base new t b c) × (s ≡ status (result t b c limit)))

  kept : (q : Query) (m : Held) (d : Verdict) → Valid q m → Good q m (step m d nothing-new)
  kept q (held p k z) d w = w , ≤-refl k , refl

  -- The slice only grows with the limit, from the slice of a client that has nothing on.
  grows : (t b c k limit : Nat) → k ≤ limit → slice-at (adding t b c) k ≼ paid t b c limit
  grows t b c zero    limit l = from-none
  grows t b c (suc f) limit l = paid-grows t b c f limit (≤-trans f (suc f) limit (more 1 f) l)

  does-occur : (t b c k : Nat) → Occurs (slice-at (adding t b c) k) t
  does-occur t b c zero    = tt
  does-occur t b c (suc f) = occurs t b c f

  by-name : (t b c k : Nat) → rows-at (adding t b c) k ≡ listed (slice-at (adding t b c) k) t b c
  by-name t b c zero    = refl
  by-name t b c (suc f) = answers-right t b c f

  -- The insertion for the two slices is right for the rows.
  inserts : (t b c k limit : Nat) → k ≤ limit → apply (edit (slice-at (adding t b c) k) (paid t b c limit) t b c) (rows-at (adding t b c) k) ≡ rows-at (adding t b c) (suc limit)
  inserts t b c k limit l = trans (cong (apply (edit (slice-at (adding t b c) k) (paid t b c limit) t b c)) (by-name t b c k))
    (trans (edit-right (slice-at (adding t b c) k) (paid t b c limit) t b c (grows t b c k limit l) (does-occur t b c k)) (sym (answers-right t b c limit)))

accept-right : (q : Query) (m : Held) (r : Message) → Valid q m → Honest r → Good q m (accept q m r)
accept-right q (held p k z) (patch q′ base new limit e s) w h = by (same q q′) refl
  where
  m = held p k z
  known-query : Query → Set
  known-query (adding t b c) = (new ≡ paid t b c limit) × ((e ≡ edit base new t b c) × (s ≡ status (result t b c limit)))
  mine : (q′ : Query) → Honest (patch q′ base new limit e s) → known-query q′
  mine (adding t b c) h = h
  up : k ≤ limit → k ≤ suc limit
  up l = ≤-trans k limit (suc limit) l (more 1 limit)

  here : (q : Query) → Valid q m → known-query q → k ≤ limit → new ≡ p → Good q m (step (held p (suc limit) s) no-rows nothing-new)
  here (adding t b c) (e₁ , _) (h₁ , _ , h₃) l i = (trans (sym i) h₁ , h₃) , up l , alike
    where
    -- The slices have the same name, so they have the same rows.
    alike : rows-at (adding t b c) k ≡ answers (result t b c limit)
    alike = trans (by-name t b c k) (trans (cong (λ p → listed p t b c) (trans (sym e₁) (trans (sym i) h₁))) (sym (answers-right t b c limit)))

  fits : (q : Query) → Valid q m → known-query q → k ≤ limit → base ≡ p → Good q m (step (held new (suc limit) s) taken e)
  fits (adding t b c) (e₁ , _) (h₁ , h₂ , h₃) l i = (h₁ , h₃) , up l , trans (cong (λ e → apply e (rows-at (adding t b c) k)) named) (inserts t b c k limit l)
    where
    named : e ≡ edit (slice-at (adding t b c) k) (paid t b c limit) t b c
    named = trans h₂ (trans (cong (λ a → edit a new t b c) (trans i e₁)) (cong (λ a → edit (slice-at (adding t b c) k) a t b c) h₁))

  by-fits : (d : Bool) → same-slice? base p ≡ d → q ≡ q′ → k ≤ limit → Good q m (if-fits q d m base new limit e s)
  by-fits false _ _ _ = kept q m (misfit base p) w
  by-fits true  i j l = fits q w (subst known-query (sym j) (mine q′ h)) l (slice-right base p i)
  by-here : (d : Bool) → same-slice? new p ≡ d → q ≡ q′ → k ≤ limit → Good q m (if-here q d m base new limit e s)
  by-here false _ j l = by-fits (same-slice? base p) refl j l
  by-here true  i j l = here q w (subst known-query (sym j) (mine q′ h)) l (slice-right new p i)
  by-new : (d : Bool) → Means k limit d → q ≡ q′ → Good q m (if-new q d m base new limit e s)
  by-new false _ _ = kept q m stale w
  by-new true  l j = by-here (same-slice? new p) refl j l
  by : (d : Bool) → same q q′ ≡ d → Good q m (if-same q d m base new limit e s)
  by false _ = kept q m other w
  by true  i = by-new (k ≤ᵇ limit) (tested k limit) (same-right q q′ i)

------------------------------------------------------------------------
-- All of them

Right : Query → Held → List Step → Set
Right q m ws = Valid q (last m ws) × ((known m ≤ known (last m ws)) × (handed (rows-at q (known m)) ws ≡ rows-at q (known (last m ws))))

heard-right : (q : Query) (m : Held) (rs : List Message) → Valid q m → AllHonest rs → Right q m (heard q m rs)
heard-right q m []       w _        = w , ≤-refl (known m) , refl
heard-right q m (r ∷ rs) w (h , hs) = by (accept q m r) (accept-right q m r w h)
  where
  by : (o : Step) → Good q m o → Right q m (then q o rs)
  by (step m′ d e) (w′ , l , i) = on (heard-right q m′ rs w′ hs)
    where
    on : Right q m′ (heard q m′ rs) → Right q m (step m′ d e ∷ heard q m′ rs)
    on (w″ , l′ , i″) = w″ , ≤-trans (known m) (known m′) (known (last m′ (heard q m′ rs))) l l′ , trans (cong (λ vs → handed vs (heard q m′ rs)) i) i″

-- From the start: the rows are the answers under one limit, in order, and so is the status.
exact : (q : Query) (rs : List Message) → AllHonest rs
      → (handed [] (heard q nothing-yet rs) ≡ rows-at q (known (last nothing-yet (heard q nothing-yet rs))))
      × (end-of (last nothing-yet (heard q nothing-yet rs)) ≡ end-at q (known (last nothing-yet (heard q nothing-yet rs))))
exact q rs hs = by (last nothing-yet (heard q nothing-yet rs)) (heard-right q nothing-yet rs (start-valid q) hs)
  where
  nothing-at : (q : Query) → [] ≡ rows-at q 0
  nothing-at (adding t b c) = refl
  by : (m : Held) → Valid q m × ((0 ≤ known m) × (handed (rows-at q 0) (heard q nothing-yet rs) ≡ rows-at q (known m)))
     → (handed [] (heard q nothing-yet rs) ≡ rows-at q (known m)) × (end-of m ≡ end-at q (known m))
  by (held p k s) ((_ , e) , _ , i) = trans (cong (λ vs → handed vs (heard q nothing-yet rs)) (nothing-at q)) i , e

------------------------------------------------------------------------
-- Asking again

-- One try: the client asks from the slice it has, and other messages arrive before the answer.
module Try (q : Query) (limit : Nat) where

  arriving : Held → List Message → Held
  arriving m us = last m (heard q m us)

  try : Held → List Message → Held
  try m us = after (accept q (arriving m us) (serve q (slice-of m) limit))

  Reached : Held → Set
  Reached m = suc limit ≤ known m

  private
    -- An answer that starts from the slice that is here, or leads to it, is of use.
    useful : (m : Held) (base : Paid) → (base ≡ slice-of m) ⊎ (slice-at q (suc limit) ≡ slice-of m) → Reached (after (accept q m (serve q base limit)))
    useful (held p k z) base = by q
      where
      by : (q : Query) → (base ≡ p) ⊎ (slice-at q (suc limit) ≡ p) → suc limit ≤ known (after (accept q (held p k z) (serve q base limit)))
      by (adding t b c) i = subst (λ d → suc limit ≤ known (after (if-same (adding t b c) d m base new limit e s))) (sym (same-self (adding t b c))) (by-new (k ≤ᵇ limit) (tested k limit))
        where
        m = held p k z
        new = paid t b c limit
        e = edit base new t b c
        s = rule b c limit
        by-here : (d : Bool) → same-slice? new p ≡ d → suc limit ≤ known (after (if-here (adding t b c) d m base new limit e s))
        by-here true  _ = ≤-refl limit
        by-here false j = on i
          where
          on : (base ≡ p) ⊎ (new ≡ p) → suc limit ≤ known (after (if-fits (adding t b c) (same-slice? base p) m base new limit e s))
          on (inl u) = subst (λ d → suc limit ≤ known (after (if-fits (adding t b c) d m base new limit e s))) (sym (trans (cong (λ a → same-slice? a p) u) (slice-self p))) (≤-refl limit)
          on (inr u) = ⊥-elim (differ (trans (sym (trans (cong (λ a → same-slice? a p) u) (slice-self p))) j))
            where
            differ : true ≡ false → ⊥
            differ ()
        by-new : (d : Bool) → Means k limit d → suc limit ≤ known (after (if-new (adding t b c) d m base new limit e s))
        by-new false l = l
        by-new true  l = by-here (same-slice? new p) refl

    late : (m : Held) (base : Paid) → suc limit ≤ known m → Reached (after (accept q m (serve q base limit)))
    late (held p k z) base l = by q
      where
      by : (q : Query) → suc limit ≤ known (after (accept q (held p k z) (serve q base limit)))
      by (adding t b c) = subst (λ d → suc limit ≤ known (after (if-same (adding t b c) d (held p k z) base (paid t b c limit) limit (edit base (paid t b c limit) t b c) (rule b c limit)))) (sym (same-self (adding t b c)))
        (subst (λ d → suc limit ≤ known (after (if-new (adding t b c) d (held p k z) base (paid t b c limit) limit (edit base (paid t b c limit) t b c) (rule b c limit)))) (sym (test-false k limit l)) l)

    -- Three slices in a row: what was asked from, what is here, and what the answer leads to
    outcome : {p r n : Paid} → p ≼ r → r ≼ n → ((p ≡ r) ⊎ (n ≡ r)) ⊎ ((p ≡ none) × (r ≡ ends))
    outcome same-slice u                   = inl (inl refl)
    outcome to-whole   u                   = inl (inr (top u))
      where
      top : {n : Paid} → whole ≼ n → n ≡ whole
      top same-slice = refl
    outcome {r = none}  from-none u = inl (inl refl)
    outcome {r = ends}  from-none u = inr (refl , refl)
    outcome {r = whole} from-none u = inl (inr (top u))
      where
      top : {n : Paid} → whole ≼ n → n ≡ whole
      top same-slice = refl

    between : (q : Query) (k k′ : Nat) → k ≤ k′ → slice-at q k ≼ slice-at q k′
    between (adding t b c) zero    k′       l = from-none
    between (adding t b c) (suc f) zero     ()
    between (adding t b c) (suc f) (suc f′) l = paid-grows t b c f f′ l

    slice-is : (m : Held) → Valid q m → slice-of m ≡ slice-at q (known m)
    slice-is (held p k z) (e , _) = e

  -- Either the client is at the limit, or it asked with nothing and got the pairs with a 0
  -- before the answer came.
  one-try : (m : Held) (us : List Message) → Valid q m → AllHonest us → Reached (try m us) ⊎ ((slice-of m ≡ none) × (slice-of (arriving m us) ≡ ends))
  one-try m us w hs = by (heard-right q m us w hs)
    where
    m′ = arriving m us
    by : Right q m (heard q m us) → Reached (try m us) ⊎ ((slice-of m ≡ none) × (slice-of m′ ≡ ends))
    by (w′ , l , _) = pick (known m′ ≤ᵇ limit) (tested (known m′) limit)
      where
      pick : (d : Bool) → Means (known m′) limit d → Reached (try m us) ⊎ ((slice-of m ≡ none) × (slice-of m′ ≡ ends))
      pick false k = inl (late m′ (slice-of m) k)
      pick true  k = on (outcome (subst (λ p → p ≼ slice-of m′) (sym (slice-is m w)) (subst (slice-at q (known m) ≼_) (sym (slice-is m′ w′)) (between q (known m) (known m′) l)))
          (subst (_≼ slice-at q (suc limit)) (sym (slice-is m′ w′)) (between q (known m′) (suc limit) (≤-trans (known m′) limit (suc limit) k (more 1 limit)))))
        where
        on : ((slice-of m ≡ slice-of m′) ⊎ (slice-at q (suc limit) ≡ slice-of m′)) ⊎ ((slice-of m ≡ none) × (slice-of m′ ≡ ends)) → Reached (try m us) ⊎ ((slice-of m ≡ none) × (slice-of m′ ≡ ends))
        on (inl i) = inl (useful m′ (slice-of m) i)
        on (inr i) = inr i

  try-valid : (m : Held) (us : List Message) → Valid q m → AllHonest us → Valid q (try m us) × (known (arriving m us) ≤ known (try m us))
  try-valid m us w hs = by (accept q m′ r) (accept-right q m′ r (fst (heard-right q m us w hs)) (serve-honest q (slice-of m) limit))
    where
    m′ = arriving m us
    r = serve q (slice-of m) limit
    by : (o : Step) → Good q m′ o → Valid q (after o) × (known m′ ≤ known (after o))
    by (step _ _ _) (w″ , l , _) = w″ , l

  -- The second try always gets there.
  two-tries : (m : Held) (us vs : List Message) → Valid q m → AllHonest us → AllHonest vs → Reached (try (try m us) vs)
  two-tries m us vs w hu hv = by (one-try m us w hu)
    where
    m₁ = try m us
    w₁ = try-valid m us w hu
    not-none : ends ≼ none → ⊥
    not-none ()
    by : Reached m₁ ⊎ ((slice-of m ≡ none) × (slice-of (arriving m us) ≡ ends)) → Reached (try m₁ vs)
    by (inl l)       = ≤-trans (suc limit) (known m₁) (known (try m₁ vs)) l (≤-trans (known m₁) (known (arriving m₁ vs)) (known (try m₁ vs)) (fst (snd (heard-right q m₁ vs (fst w₁) hv))) (snd (try-valid m₁ vs (fst w₁) hv)))
    by (inr (_ , i)) = on (one-try m₁ vs (fst w₁) hv)
      where
      on : Reached (try m₁ vs) ⊎ ((slice-of m₁ ≡ none) × (slice-of (arriving m₁ vs) ≡ ends)) → Reached (try m₁ vs)
      on (inl l)       = l
      on (inr (j , _)) = ⊥-elim (not-none (subst (_≼ none) (trans (sym (slice-is (arriving m us) (fst (heard-right q m us w hu)))) i)
        (subst (slice-at q (known (arriving m us)) ≼_) (trans (sym (slice-is m₁ (fst w₁))) j) (between q (known (arriving m us)) (known m₁) (snd w₁)))))

------------------------------------------------------------------------
-- A patch from a sender that isn't trusted

private
  status-same : (s r : Status) → same-status s r ≡ true → s ≡ r
  status-same cut       cut       h = refl
  status-same exhausted exhausted h = refl
  status-same cut       exhausted ()
  status-same exhausted cut       ()

  edit-same : (e d : Edit) → same-edit e d ≡ true → e ≡ d
  edit-same (insert n rows) (insert n′ rows′) h = by (both (equal n n′) _ h)
    where
    by : ((equal n n′) ≡ true) × (same-rows rows rows′ ≡ true) → insert n rows ≡ insert n′ rows′
    by (i , j) = trans (cong (λ n → insert n rows) (equal-right n n′ i)) (cong (insert n′) (rows-right rows rows′ j))

-- What passes is honest. So a client that lets only this through needs to trust nobody.
vouched-honest : (r : Message) → vouched r ≡ true → Honest r
vouched-honest (patch (adding t b c) base new limit e s) h = by (both (same-slice? new p) _ h)
  where
  p = paid t b c limit
  by : (same-slice? new p ≡ true) × (choose (same-status s (rule b c limit)) (same-edit e (edit base p t b c)) false ≡ true) → Honest (patch (adding t b c) base new limit e s)
  by (i , h′) = on (both (same-status s (rule b c limit)) _ h′)
    where
    on : (same-status s (rule b c limit) ≡ true) × (same-edit e (edit base p t b c) ≡ true) → Honest (patch (adding t b c) base new limit e s)
    on (j , k) = slice-right new p i , trans (edit-same e (edit base p t b c) k) (cong (λ a → edit base a t b c) (sym (slice-right new p i))) , trans (status-same s (rule b c limit) j) (sym (status-right t b c limit))
