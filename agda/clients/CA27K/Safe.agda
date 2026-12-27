{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27K: whatever arrives, in whatever order and however often, the rows handed on are
-- exactly the answers under the greatest limit accepted. The one assumption is that each reply
-- tells the truth about its own label. It is shown for every search whose answers only go on
-- at the end when fuel is added.
module CA27K.Safe where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (Outcome; answers; Status; status; cut; exhausted; _≤_; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic
open import CA13D.General using (size)
open import CA25M.Updates using (skip)
open import CA27K.Accept

private
  ++-assoc : {A : Set} (us vs ws : List A) → (us ++ vs) ++ ws ≡ us ++ (vs ++ ws)
  ++-assoc []       vs ws = refl
  ++-assoc (u ∷ us) vs ws = cong (u ∷_) (++-assoc us vs ws)

  nothing-more : {A : Set} (vs : List A) → vs ++ [] ≡ vs
  nothing-more []       = refl
  nothing-more (v ∷ vs) = cong (v ∷_) (nothing-more vs)

  size-++ : {A : Set} (us vs : List A) → size (us ++ vs) ≡ size us + size vs
  size-++ []       vs = refl
  size-++ (u ∷ us) vs = cong suc (size-++ us vs)

  skip-nil : {A : Set} (n : Nat) → skip {A} n [] ≡ []
  skip-nil zero    = refl
  skip-nil (suc n) = refl

  skip-twice : {A : Set} (m n : Nat) (vs : List A) → skip n (skip m vs) ≡ skip (m + n) vs
  skip-twice zero    n vs       = refl
  skip-twice (suc m) n []       = skip-nil n
  skip-twice (suc m) n (v ∷ vs) = skip-twice m n vs

  skip-all : {A : Set} (n : Nat) (vs : List A) → size vs ≤ n → skip n vs ≡ []
  skip-all zero    []       l = refl
  skip-all (suc n) []       l = refl
  skip-all (suc n) (v ∷ vs) l = skip-all n vs l

  both-ways : (m n : Nat) → m ≤ n → n ≤ m → m ≡ n
  both-ways zero    zero    l k = refl
  both-ways (suc m) (suc n) l k = cong suc (both-ways m n l k)

  -- Every element has the property.
  Each : {A : Set} → (A → Set) → List A → Set
  Each P []       = ⊤
  Each P (v ∷ vs) = P v × Each P vs

-- `Begins us vs`: us is the beginning of vs, as computed from its size.
Begins : {A : Set} → List A → List A → Set
Begins us vs = (size us ≤ size vs) × (us ++ skip (size us) vs ≡ vs)

module _ {Query Row : Set} (same : Query → Query → Bool) (same-right : (q q′ : Query) → same q q′ ≡ true → q ≡ q′)
         (found : Query → Nat → Outcome Row)
         (goes-on : (q : Query) (f f′ : Nat) → f ≤ f′ → Begins (answers (found q f)) (answers (found q f′)))
  where

  -- A reply tells the truth about its own label. The query may be any, and the limit and the
  -- start too: this covers every reply that a right server ever sent to anyone.
  Honest : Message Query Row → Set
  Honest (message q start limit vs s) = (vs ≡ skip start (answers (found q limit))) × (s ≡ status (found q limit))

  AllHonest : List (Message Query Row) → Set
  AllHonest = Each Honest

  -- The network's part. It delivers nothing that wasn't sent. It may lose, repeat and reorder.
  Delivered : List (Message Query Row) → List (Message Query Row) → Set
  Delivered sent = Each (_∈ sent)

  arrives : (sent rs : List (Message Query Row)) → ((r : Message Query Row) → r ∈ sent → Honest r) → Delivered sent rs → AllHonest rs
  arrives sent []       h _        = tt
  arrives sent (r ∷ rs) h (i , is) = h r i , arrives sent rs h is

  module _ (q : Query) where

    -- The answers under every limit below k
    before : Nat → List Row
    before zero    = []
    before (suc f) = answers (found q f)

    ends-at : Nat → Status
    ends-at zero    = cut
    ends-at (suc f) = status (found q f)

    before-on : (k f : Nat) → k ≤ suc f → Begins (before k) (before (suc f))
    before-on zero    f l = tt , refl
    before-on (suc e) f l = goes-on q e f l

    Valid : Mark → Set
    Valid (mark n k s) = (n ≡ size (before k)) × (s ≡ ends-at k)

    start-valid : Valid nothing-yet
    start-valid = refl , refl

    -- What one reply does to a valid mark
    Good : Mark → Step Row → Set
    Good m (step m′ d vs) = Valid m′ × ((known m ≤ known m′) × (before (known m) ++ vs ≡ before (known m′)))

    private
      kept : (m : Mark) (d : Verdict) → Valid m → Good m (step m d [])
      kept (mark n k z) d w = w , ≤-refl k , nothing-more (before k)

      -- The rows of an honest reply without those that are here
      fresh : (n k start limit : Nat) (vs : List Row) → n ≡ size (before k) → start ≤ n → vs ≡ skip start (answers (found q limit))
            → skip (n - start) vs ≡ skip (size (before k)) (answers (found q limit))
      fresh n k start limit vs e l h = trans (cong (skip (n - start)) h) (trans (skip-twice start (n - start) _)
        (cong (λ i → skip i (answers (found q limit))) (trans (restores n start l) e)))

      takes : (rule : Rule) (n k : Nat) (z : Status) (limit : Nat) (new : List Row) (s : Status) → n ≡ size (before k) → k ≤ limit
            → new ≡ skip (size (before k)) (answers (found q limit)) → s ≡ status (found q limit)
            → Good (mark n k z) (take same rule q n limit new s)
      takes rule n k z limit new s e l h h′ = (counts , h′) , ≤-trans k limit (suc limit) l (more 1 limit) , whole
        where
        on : Begins (before k) (answers (found q limit))
        on = before-on k limit (≤-trans k limit (suc limit) l (more 1 limit))
        whole : before k ++ new ≡ answers (found q limit)
        whole = trans (cong (before k ++_) h) (snd on)
        counts : n + size new ≡ size (answers (found q limit))
        counts = trans (cong (_+ size new) e) (trans (sym (size-++ (before k) new)) (cong size whole))

    accept-right : (rule : Rule) (m : Mark) (r : Message Query Row) → Valid m → Honest r → Good m (accept same rule q m r)
    accept-right rule (mark n k z) (message q′ start limit vs s) (e , e′) (h , h′) = by (same q q′) refl
      where
      m = mark n k z
      by-over : (rule : Rule) (d : Bool) → Means n start d → start ≤ n → q ≡ q′ → k ≤ limit → Good m (if-over same rule q rule d m start limit vs s)
      by-over strict   false _ _ _ _ = kept m partly (e , e′)
      by-over strict   true  l i p j = takes strict n k z limit vs s e j
        (trans (subst (λ i → vs ≡ skip (n - i) vs) (both-ways n start l i) (cong (λ i → skip i vs) (sym (nothing-left n n (≤-refl n)))))
          (fresh n k start limit vs e i (trans h (cong (λ q → skip start (answers (found q limit))) (sym p)))))
        (trans h′ (cong (λ q → status (found q limit)) (sym p)))
      by-over trimming d     _ i p j = takes trimming n k z limit _ s e j
        (fresh n k start limit vs e i (trans h (cong (λ q → skip start (answers (found q limit))) (sym p))))
        (trans h′ (cong (λ q → status (found q limit)) (sym p)))
      by-near : (d : Bool) → Means start n d → q ≡ q′ → k ≤ limit → Good m (if-near same rule q d m start limit vs s)
      by-near false _ _ _ = kept m gap (e , e′)
      by-near true  i p j = by-over rule (n ≤ᵇ start) (tested n start) i p j
      by-new : (d : Bool) → Means k limit d → q ≡ q′ → Good m (if-new same rule q d m start limit vs s)
      by-new false _ _ = kept m stale (e , e′)
      by-new true  j p = by-near (start ≤ᵇ n) (tested start n) p j
      by : (d : Bool) → same q q′ ≡ d → Good m (if-same same rule q d m start limit vs s)
      by false _ = kept m other (e , e′)
      by true  p = by-new (k ≤ᵇ limit) (tested k limit) (same-right q q′ p)

    -- All replies, from any valid mark
    Right : Mark → List (Step Row) → Set
    Right m ws = Valid (last m ws) × ((known m ≤ known (last m ws)) × (before (known m) ++ handed ws ≡ before (known (last m ws))))

    heard-right : (rule : Rule) (m : Mark) (rs : List (Message Query Row)) → Valid m → AllHonest rs → Right m (heard same rule q m rs)
    heard-right rule m []       w _        = w , ≤-refl (known m) , nothing-more (before (known m))
    heard-right rule m (r ∷ rs) w (h , hs) = by (accept same rule q m r) (accept-right rule m r w h)
      where
      by : (o : Step Row) → Good m o → Right m (then same rule q o rs)
      by (step m′ d vs) (w′ , l , e) = on (heard-right rule m′ rs w′ hs)
        where
        on : Right m′ (heard same rule q m′ rs) → Right m (step m′ d vs ∷ heard same rule q m′ rs)
        on (w″ , l′ , e″) = w″ , ≤-trans (known m) (known m′) _ l l′ ,
          trans (sym (++-assoc (before (known m)) vs _)) (trans (cong (_++ handed (heard same rule q m′ rs)) e) e″)

    -- From the start: the rows handed on are the answers under one limit, no more and no less.
    exact : (rule : Rule) (rs : List (Message Query Row)) → AllHonest rs
          → handed (heard same rule q nothing-yet rs) ≡ before (known (last nothing-yet (heard same rule q nothing-yet rs)))
    exact rule rs hs = snd (snd (heard-right rule nothing-yet rs start-valid hs))

    ----------------------------------------------------------------------
    -- Nothing is lost for good: a retry

    private
      last-then : (rule : Rule) (m : Mark) (us rs : List (Message Query Row)) → last m (heard same rule q m (us ++ rs)) ≡ last (last m (heard same rule q m us)) (heard same rule q (last m (heard same rule q m us)) rs)
      last-then rule m []       rs = refl
      last-then rule m (u ∷ us) rs = by (accept same rule q m u)
        where
        by : (o : Step Row) → last m (then same rule q o (us ++ rs)) ≡ last (last m (then same rule q o us)) (heard same rule q (last m (then same rule q o us)) rs)
        by (step m′ d vs) = last-then rule m′ us rs

      parts : (us : List (Message Query Row)) {rs : List (Message Query Row)} → AllHonest (us ++ rs) → AllHonest us × AllHonest rs
      parts []       hs       = tt , hs
      parts (u ∷ us) (h , hs) = (h , fst (parts us hs)) , snd (parts us hs)

      one : Step Row → Mark
      one (step m _ _) = m

      last-one : (rule : Rule) (m : Mark) (r : Message Query Row) (rs : List (Message Query Row)) → last m (heard same rule q m (r ∷ rs)) ≡ last (one (accept same rule q m r)) (heard same rule q (one (accept same rule q m r)) rs)
      last-one rule m r rs = by (accept same rule q m r)
        where
        by : (o : Step Row) → last m (then same rule q o rs) ≡ last (one o) (heard same rule q (one o) rs)
        by (step _ _ _) = refl

    -- A reply that starts within what is here brings the client to its limit, or finds it there.
    Fits : Rule → Nat → Nat → Set
    Fits strict   start n = start ≡ n
    Fits trimming start n = start ≤ n

    reaches : (same-self : same q q ≡ true) (rule : Rule) (m : Mark) (start limit : Nat) (vs : List Row) (s : Status)
            → Fits rule start (counted-to m) → suc limit ≤ known (one (accept same rule q m (message q start limit vs s)))
    reaches same-self rule (mark n k z) start limit vs s w = subst (λ d → suc limit ≤ known (one (if-same same rule q d m start limit vs s))) (sym same-self) (by-new (k ≤ᵇ limit) (tested k limit))
      where
      m = mark n k z
      near : (rule : Rule) → Fits rule start n → start ≤ n
      near strict   e = reflexive e
      near trimming l = l
      by-over : (rule : Rule) → Fits rule start n → suc limit ≤ known (one (if-over same rule q rule (n ≤ᵇ start) m start limit vs s))
      by-over strict   e = subst (λ d → suc limit ≤ known (one (if-over same strict q strict d m start limit vs s))) (sym (test-true n start (reflexive (sym e)))) (≤-refl limit)
      by-over trimming l = ≤-refl limit
      by-new : (d : Bool) → Means k limit d → suc limit ≤ known (one (if-new same rule q d m start limit vs s))
      by-new false l = l
      by-new true  l = subst (λ d → suc limit ≤ known (one (if-near same rule q d m start limit vs s))) (sym (test-true start n (near rule w))) (by-over rule w)

    -- The count never falls.
    count-grows : (rule : Rule) (m : Mark) (rs : List (Message Query Row)) → Valid m → AllHonest rs → counted-to m ≤ counted-to (last m (heard same rule q m rs))
    count-grows rule (mark n k z) rs (e , e′) hs = by (last m (heard same rule q m rs)) (handed (heard same rule q m rs)) (heard-right rule m rs (e , e′) hs)
      where
      m = mark n k z
      by : (m′ : Mark) (vs : List Row) → Valid m′ × ((k ≤ known m′) × (before k ++ vs ≡ before (known m′))) → n ≤ counted-to m′
      by (mark n′ k′ z′) vs ((e₁ , _) , _ , e₂) = subst (n ≤_) (trans (cong (_+ size vs) e) (trans (sym (size-++ (before k) vs)) (trans (cong size e₂) (sym e₁))))
        (subst (n ≤_) (+-comm (size vs) n) (more (size vs) n))

    -- A client asks once from where it stands. Other replies may arrive first, and after it.
    -- When the reply comes, the client has all answers under its limit. The strict rule needs
    -- that no row arrived in between.
    retry : (same-self : same q q ≡ true) (rule : Rule) (m : Mark) (us rs : List (Message Query Row)) (limit : Nat) (vs : List Row) (s : Status)
          → Valid m → AllHonest (us ++ (message q (counted-to m) limit vs s ∷ rs))
          → (rule ≡ strict → counted-to (last m (heard same rule q m us)) ≡ counted-to m)
          → suc limit ≤ known (last m (heard same rule q m (us ++ (message q (counted-to m) limit vs s ∷ rs))))
    retry same-self rule m us rs limit vs s w hs still = by (parts us hs)
      where
      r = message q (counted-to m) limit vs s
      m₁ = last m (heard same rule q m us)
      m₂ = one (accept same rule q m₁ r)
      by : AllHonest us × AllHonest (r ∷ rs) → suc limit ≤ known (last m (heard same rule q m (us ++ (r ∷ rs))))
      by (hu , h , hr) = subst (λ m → suc limit ≤ known m) (sym (trans (last-then rule m us (r ∷ rs)) (last-one rule m₁ r rs)))
        (≤-trans (suc limit) (known m₂) _ (reaches same-self rule m₁ (counted-to m) limit vs s (fits rule still))
          (later (accept same rule q m₁ r) (accept-right rule m₁ r (fst (heard-right rule m us w hu)) h)))
        where
        fits : (rule′ : Rule) → (rule′ ≡ strict → counted-to m₁ ≡ counted-to m) → Fits rule′ (counted-to m) (counted-to m₁)
        fits strict   e = sym (e refl)
        fits trimming _ = count-grows rule m us w hu
        later : (o : Step Row) → Good m₁ o → known (one o) ≤ known (last (one o) (heard same rule q (one o) rs))
        later (step m′ d ws) (w′ , _) = fst (snd (heard-right rule m′ rs w′ hr))

    ----------------------------------------------------------------------
    -- What the limit in the label is for. Without it a stale reply does no harm to the rows.

    stale-adds-nothing : (m : Mark) (start limit : Nat) (vs : List Row) (s : Status) → Valid m → Honest (message q start limit vs s)
                       → suc limit ≤ known m → start ≤ counted-to m → skip (counted-to m - start) vs ≡ []
    stale-adds-nothing (mark n zero z)    start limit vs s w       h       l i = ⊥-elim l
    stale-adds-nothing (mark n (suc f) z) start limit vs s (e , _) (h , _) l i = trans (fresh n (suc f) start limit vs e i h)
      (skip-all (size (answers (found q f))) (answers (found q limit)) (fst (goes-on q limit f l)))
