{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25M: the updates are right for every target, both bounds, every fuel and every
-- list of grants. What was received and what is new are together the answers of a new
-- search, in order and each once.
module CA25M.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (sound)
open import CA10E.Budgets using (≤-trans)
open import CA11H.Workload using (tied; result)
open import CA13D.Arithmetic
open import CA13D.Draws
open import CA13D.Threshold
open import CA13D.General
open import CA13D.Tied using (change-interval)
open import CA23M.Client using (Reply; reply)
open import CA24G.Price using (line; price; request-sifted)
open import CA24G.Runs using (sift; within; in-sift-to; in-sift-from)
open import CA25M.Updates

------------------------------------------------------------------------
-- Lists

private
  minus-zero : (n : Nat) → n - 0 ≡ n
  minus-zero zero    = refl
  minus-zero (suc n) = refl

  -- Without the first h, the numbers from a on begin at a + h.
  skip-steps : (m t h a n : Nat) → skip h (pays m t (steps a n)) ≡ pays m t (steps (a + h) (n - h))
  skip-steps m t zero    a n       = trans (cong (λ i → pays m t (steps a i)) (sym (minus-zero n))) (cong (λ i → pays m t (steps i (n - 0))) (sym (+-zero a)))
  skip-steps m t (suc h) a zero    = refl
  skip-steps m t (suc h) a (suc n) = trans (skip-steps m t h (suc a) n) (cong (λ i → pays m t (steps i (n - h))) (sym (+-suc a h)))

  skip-none : {A : Set} (h : Nat) → skip {A} h [] ≡ []
  skip-none zero    = refl
  skip-none (suc h) = refl

  join-steps : (m t a k n : Nat) → k ≤ n → pays m t (steps a k) ++ skip k (pays m t (steps a n)) ≡ pays m t (steps a n)
  join-steps m t a zero    n       l = refl
  join-steps m t a (suc k) (suc n) l = cong (pay m t a ∷_) (join-steps m t (suc a) k n l)

  ++-assoc : {A : Set} (us vs ws : List A) → (us ++ vs) ++ ws ≡ us ++ (vs ++ ws)
  ++-assoc []       vs ws = refl
  ++-assoc (u ∷ us) vs ws = cong (u ∷_) (++-assoc us vs ws)

  size-skip : {A : Set} (h : Nat) (vs : List A) → h ≤ size vs → h + size (skip h vs) ≡ size vs
  size-skip zero    vs       l = refl
  size-skip (suc h) (v ∷ vs) l = cong suc (size-skip h vs l)

-- The span's answers without the first h
new-right : (m t h : Nat) (s : Span) → pays m t (new-coins h s) ≡ skip h (payments m t s)
new-right m t h none         = sym (skip-none h)
new-right m t h (span a _ n) = sym (skip-steps m t h a n)

module _ (p t b c : Nat) where
  private
    m = suc p
    low = lowest m t b

  paid : Nat → List (Nat × Nat)
  paid fuel = payments m t (affordable p t b c fuel)

  held : Nat → Nat
  held fuel = count (affordable p t b c fuel)

  ----------------------------------------------------------------------
  -- With more fuel the span begins at the same place and is no shorter.

  private
    From : Span → Set
    From none         = ⊤
    From (span a _ _) = a ≡ low

    from-low : (fuel : Nat) → From (affordable p t b c fuel)
    from-low fuel = tried r _ (tried (r - 1) _ (tried (r - 1 - 1) none tt))
      where
      r = reach p t b c fuel
      tried : (y : Nat) (o : Span) → From o → From (attempt (passes m t b c fuel) low y o)
      tried y o w = by (passes m t b c fuel y)
        where
        by : (d : Bool) → From (choose d (upto low y) o)
        by true  = refl
        by false = w

    still : (f f′ : Nat) → f ≤ f′ → (y : Nat) → Within (affordable p t b c f) y → Within (affordable p t b c f′) y
    still f f′ l y i = complete p t b c f′ y (fst a , ≤-trans (due m t b c y) (t + f) (t + f′) (snd a) (+-mono t t f f′ (≤-refl t) l))
      where
      a = sound p t b c f y i

    longer : (s s′ : Span) → Proper s → Proper s′ → From s → From s′ → ((y : Nat) → Within s y → Within s′ y)
           → (count s ≤ count s′) × (payments m t s ++ skip (count s) (payments m t s′) ≡ payments m t s′)
    longer none         s′              w w′ q q′ h = tt , refl
    longer (span a l n) none            w w′ q q′ h = ⊥-elim (h a (≤-refl a , fst w))
    longer (span a l n) (span a′ l′ n′) (w , e) (w′ , e′) q q′ h = fits , trans (cong (λ i → pays m t (steps i n) ++ skip n (pays m t (steps a′ n′))) (trans q (sym q′))) (join-steps m t a′ n n′ fits)
      where
      fits : n ≤ n′
      fits = ≤-cancel a n n′ (subst (_≤ a + n′) (sym e) (subst (suc l ≤_) (trans (sym e′) (cong (_+ n′) (trans q′ (sym q)))) (snd (h l (w , ≤-refl l)))))

  held-grows : (f f′ : Nat) → f ≤ f′ → held f ≤ held f′
  held-grows f f′ l = fst (longer _ _ (proper p t b c f) (proper p t b c f′) (from-low f) (from-low f′) (still f f′ l))

  -- What was received and what is new
  joined : (f f′ : Nat) → f ≤ f′ → paid f ++ skip (held f) (paid f′) ≡ paid f′
  joined f f′ l = snd (longer _ _ (proper p t b c f) (proper p t b c f′) (from-low f) (from-low f′) (still f f′ l))

  ----------------------------------------------------------------------
  -- One update, as answers and as a status

  news : (f f′ : Nat) → List (Nat × Nat)
  news f f′ = pays m t (new-coins (held f) (affordable p t b c f′))

  news-joined : (f f′ : Nat) → f ≤ f′ → answers (request m t b c f) ++ news f f′ ≡ answers (request m t b c f′)
  news-joined f f′ l = trans (cong (λ o → answers o ++ news f f′) (general p t b c f))
    (trans (cong (paid f ++_) (new-right m t (held f) (affordable p t b c f′))) (trans (joined f f′ l) (sym (cong answers (general p t b c f′)))))

  news-size : (f f′ : Nat) → f ≤ f′ → held f + size (news f f′) ≡ held f′
  news-size f f′ l = trans (cong (λ vs → held f + size vs) (new-right m t (held f) (affordable p t b c f′)))
    (trans (size-skip (held f) (paid f′) (subst (held f ≤_) (sym all) (held-grows f f′ l))) all)
    where
    all : size (paid f′) ≡ held f′
    all = counted m t (affordable p t b c f′)

  one-told : (f g : Nat) (gs : List Nat) → follow p t b c (held f) f (g ∷ gs)
           ≡ reply (news f (f + g)) (status (request m t b c (f + g))) ∷ follow p t b c (held (f + g)) (f + g) gs
  one-told f g gs = by (affordable p t b c (f + g)) refl
    where
    f′ = f + g
    state : ended ((b + c) ≤ᵇ f′) ≡ status (request m t b c f′)
    state = sym (request-status m t b c f′)
    l : f ≤ f′
    l = subst (f ≤_) (+-comm g f) (more g f)
    nought : (n : Nat) → n ≤ 0 → n ≡ 0
    nought zero _ = refl
    by : (s : Span) → affordable p t b c f′ ≡ s → told p t b c (held f) f′ gs s ≡ reply (pays m t (new-coins (held f) s)) (status (request m t b c f′)) ∷ follow p t b c (count s) f′ gs
    by none         q = trans (cong (λ z → reply [] z ∷ follow p t b c (held f) f′ gs) state)
      (cong (λ h → reply [] (status (request m t b c f′)) ∷ follow p t b c h f′ gs) (nought (held f) (subst (held f ≤_) (cong count q) (held-grows f f′ l))))
    by (span a k n) q = cong (λ z → reply (pays m t (steps (a + held f) (n - held f))) z ∷ follow p t b c n f′ gs) state

  ----------------------------------------------------------------------
  -- All updates, against any search with these outcomes that starts anew each time

  follow-right : (all : Nat → Outcome (Nat × Nat)) → ((fuel : Nat) → all fuel ≡ request m t b c fuel)
               → (f : Nat) (gs : List Nat) → follow p t b c (held f) f gs ≡ again all (held f) f gs
  follow-right all same f []       = refl
  follow-right all same f (g ∷ gs) = trans (one-told f g gs) (trans (cong (reply (news f f′) (status (request m t b c f′)) ∷_) (follow-right all same f′ gs))
    (trans (cong (λ h → reply (news f f′) (status (request m t b c f′)) ∷ again all h f′ gs) (sym (news-size f f′ l)))
    (trans (cong (λ vs → kept all (held f) f′ gs vs (status (request m t b c f′))) fresh) (sym (cong (once all (held f) f′ gs) (same f′))))))
    where
    f′ = f + g
    l : f ≤ f′
    l = subst (f ≤_) (+-comm g f) (more g f)
    fresh : news f f′ ≡ skip (held f) (answers (request m t b c f′))
    fresh = trans (new-right m t (held f) (affordable p t b c f′)) (cong (skip (held f)) (sym (cong answers (general p t b c f′))))

  granted : Nat → List Nat → Nat
  granted f []       = f
  granted f (g ∷ gs) = granted (f + g) gs

  found : Reply → List (Nat × Nat)
  found (reply vs _) = vs

  rows : List Reply → List (Nat × Nat)
  rows []       = []
  rows (r ∷ rs) = found r ++ rows rs

  -- Whatever the grants are, the client ends with the answers for their sum.
  all-joined : (f : Nat) (gs : List Nat) → answers (request m t b c f) ++ rows (follow p t b c (held f) f gs) ≡ answers (request m t b c (granted f gs))
  all-joined f []       = nothing-more (answers (request m t b c f))
    where
    nothing-more : {A : Set} (vs : List A) → vs ++ [] ≡ vs
    nothing-more []       = refl
    nothing-more (v ∷ vs) = cong (v ∷_) (nothing-more vs)
  all-joined f (g ∷ gs) = trans (cong (λ rs → answers (request m t b c f) ++ rows rs) (one-told f g gs))
    (trans (sym (++-assoc (answers (request m t b c f)) (news f f′) _)) (trans (cong (_++ rows (follow p t b c (held f′) f′ gs)) (news-joined f f′ l)) (all-joined f′ gs)))
    where
    f′ = f + g
    l : f ≤ f′
    l = subst (f ≤_) (+-comm g f) (more g f)

  ----------------------------------------------------------------------
  -- Order, and each answer once

  private
    parted : (us vs : List (Nat × Nat)) → Ordered (us ++ vs) → (Ordered vs) × ((v w : Nat × Nat) → v ∈ us → w ∈ vs → Before v w)
    parted []       vs o       = o , λ v w ()
    parted (u ∷ us) vs (f , o) = fst (parted us vs o) , earlier
      where
      earlier : (v w : Nat × Nat) → v ∈ (u ∷ us) → w ∈ vs → Before v w
      earlier v w (inl e) j = f′ v w e j
        where
        f′ : (v w : Nat × Nat) → u ≡ v → w ∈ vs → Before v w
        f′ v w e j = subst (λ z → Before z w) e (f w (∈-++ʳ us j))
      earlier v w (inr i) j = snd (parted us vs o) v w i j

    itself : (v : Nat × Nat) → Before v v → ⊥
    itself (x , y) (inl l)       = never x l
    itself (x , y) (inr (_ , l)) = never y l

  news-ordered : (f f′ : Nat) → f ≤ f′ → Ordered (news f f′)
  news-later   : (f f′ : Nat) → f ≤ f′ → (v w : Nat × Nat) → v ∈ answers (request m t b c f) → w ∈ news f f′ → Before v w
  private
    both-parts : (f f′ : Nat) → f ≤ f′ → (Ordered (news f f′)) × ((v w : Nat × Nat) → v ∈ answers (request m t b c f) → w ∈ news f f′ → Before v w)
    both-parts f f′ l = parted (answers (request m t b c f)) (news f f′) (subst Ordered (sym (news-joined f f′ l)) (request-ordered m t b c f′))
  news-ordered f f′ l = fst (both-parts f f′ l)
  news-later   f f′ l = snd (both-parts f f′ l)

  not-again : (f f′ : Nat) → f ≤ f′ → (v : Nat × Nat) → v ∈ answers (request m t b c f) → v ∈ news f f′ → ⊥
  not-again f f′ l v i j = itself v (news-later f f′ l v v i j)

  -- The new ones are the solutions whose price lies in between.
  Between : Nat → Nat → Nat × Nat → Set
  Between f f′ v = (v ∈ line m t b c) × ((suc f ≤ price b c v) × (price b c v ≤ f′))

  news-to : (f f′ : Nat) → f ≤ f′ → (v : Nat × Nat) → v ∈ news f f′ → Between f f′ v
  news-to f f′ l v i = fst a , by (price b c v ≤ᵇ f) (tested (price b c v) f) , snd a
    where
    a = in-sift-to (price b c) f′ v (line m t b c) (subst (v ∈_) (request-sifted m t b c f′) (subst (v ∈_) (news-joined f f′ l) (∈-++ʳ (answers (request m t b c f)) i)))
    by : (d : Bool) → Means (price b c v) f d → suc f ≤ price b c v
    by true  k = ⊥-elim (not-again f f′ l v (subst (v ∈_) (sym (request-sifted m t b c f)) (in-sift-from (price b c) f v (line m t b c) (fst a) k)) i)
    by false k = k

  news-from : (f f′ : Nat) → f ≤ f′ → (v : Nat × Nat) → Between f f′ v → v ∈ news f f′
  news-from f f′ l v (i , k , k′) = by (∈-++⁻ (answers (request m t b c f)) (subst (v ∈_) (sym (news-joined f f′ l)) (subst (v ∈_) (sym (request-sifted m t b c f′)) (in-sift-from (price b c) f′ v (line m t b c) i k′))))
    where
    by : (v ∈ answers (request m t b c f)) ⊎ (v ∈ news f f′) → v ∈ news f f′
    by (inl j) = ⊥-elim (never f (≤-trans (suc f) (price b c v) f k (snd (in-sift-to (price b c) f v (line m t b c) (subst (v ∈_) (request-sifted m t b c f) j)))))
    by (inr j) = j

------------------------------------------------------------------------
-- The generated `change` of CA11H, the coin worth 2

change-is : (t b c fuel : Nat) → result tied t b c fuel ≡ request 1 t b c fuel
change-is t b c fuel = trans (change-interval t b c fuel) (sym (general 0 t b c fuel))

change-news : (t b c f f′ : Nat) → f ≤ f′ → answers (result tied t b c f) ++ news 0 t b c f f′ ≡ answers (result tied t b c f′)
change-news t b c f f′ l = trans (cong (λ o → answers o ++ news 0 t b c f f′) (change-is t b c f)) (trans (news-joined 0 t b c f f′ l) (sym (cong answers (change-is t b c f′))))

change-follow : (t b c f : Nat) (gs : List Nat) → follow 0 t b c (held 0 t b c f) f gs ≡ again (result tied t b c) (held 0 t b c f) f gs
change-follow t b c = follow-right 0 t b c (result tied t b c) (change-is t b c)
