{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11J: what a client of the search by rounds may rely on, however it asks. The
-- certificate is the one that each engine has. So after any requests, each position that
-- was given has a derivation in the source, and no two share one; and when the session says
-- `exhausted`, nothing is missing. That it finds the same as an engine follows from the
-- certificates alone. The order isn't the engines', and nothing here says that it is.
module CA11J.RoundsCertified where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Meaning.Demand using (Val)
open import CA10A.Answers
open import CA10A.Provider
open import CA10J.Linked
open import CA11D.Maps
open import CA11F.Machine using (length)
open import CA14G.Machine using (item; onto; module Keep)
open import CA14G.Demand as D using (Behind; requests)
open import CA11J.Engines
open import CA11J.Certified using (answers-of)
open import CA11J.Rounds

private variable
  A : Set
  v : A

------------------------------------------------------------------------
-- The step stays one, so a session is CA14G's search, and its requests are CA14G's

private
  one-step : (k q : Nat) (s : Keep.Search A) → Keep.gap (Keep.ask by-one k q s) ≡ Keep.gap s
  one-step zero    q       s                                                         = refl
  one-step (suc k) zero    s                                                         = refl
  one-step (suc k) (suc q) (Keep.search′ g (Keep.state vs [] []))                    = refl
  one-step (suc k) (suc q) (Keep.search′ g (Keep.state vs [] (w ∷ ws)))              = one-step (suc k) q _
  one-step (suc k) (suc q) (Keep.search′ g (Keep.state vs (item n δ t ∷ ps) ws))     = one-step (Keep.still t k) q _

-- What was given is the same, and what is left.
Same : (rs : List Request) (s : Session A) → List (List A) × Keep.Search A → Set
Same rs s r = (D.given (fst r) ≡ fst (serve rs s)) × (snd r ≡ resumed (snd (serve rs s)))

opaque
  unfolding more

  more-is : (k q : Nat) (s : Session A) → more (k answers-within q) s ≡ paused (Keep.ask by-one k q (resumed s))
  more-is k q s = refl

private
  -- CA14G has a request as a pair.
  pairs : List Request → List (Nat × Nat)
  pairs []                        = []
  pairs ((k answers-within q) ∷ rs) = (k , q) ∷ pairs rs

as-requests : (rs : List Request) (s : Session A) → Same rs s (requests by-one (pairs rs) (resumed s))
as-requests []                                     s = refl , refl
as-requests {A = A} ((k answers-within q) ∷ rs) s =
  subst (λ m → Served m (after a)) (sym (more-is k q s)) (go a (one-step k q (resumed s)))
  where
  a = Keep.ask by-one k q (resumed s)

  -- What CA14G does with the later requests, from any state of the search.
  after : Keep.Search A → List (List A) × Keep.Search A
  after a = (fst c ∷ fst r) , snd r
    where
    c = Keep.collect (Keep.now′ a)
    r = requests by-one (pairs rs) (Keep.search′ (Keep.gap a) (snd c))

  Served : List A × Session A → List (List A) × Keep.Search A → Set
  Served m r = (D.given (fst r) ≡ fst (serve-on rs m)) × (snd r ≡ resumed (snd (serve-on rs m)))

  go : (a : Keep.Search A) → Keep.gap a ≡ zero → Served (paused a) (after a)
  go (Keep.search′ .zero (Keep.state vs ps ws)) refl = cong (_ ++_) (fst rest) , snd rest
    where rest = as-requests rs (session ps ws)

------------------------------------------------------------------------
-- One request: exactly as many answers as were asked for, or all that the quota buys

private
  length-onto : (vs ys : List A) → length (onto vs ys) ≡ length vs + length ys
  length-onto []       ys = refl
  length-onto (x ∷ vs) ys = trans (length-onto vs (x ∷ ys)) (+-suc (length vs) (length ys))
    where
    +-suc : (m n : Nat) → m + suc n ≡ suc (m + n)
    +-suc zero    n = refl
    +-suc (suc m) n = cong suc (+-suc m n)

  +-zero : (m : Nat) → m + 0 ≡ m
  +-zero zero    = refl
  +-zero (suc m) = cong suc (+-zero m)

  counted : (a : Keep.Search A) → length (fst (paused a)) ≡ length (Keep.latest (Keep.now′ a))
  counted (Keep.search′ _ (Keep.state vs ps ws)) = trans (length-onto vs []) (+-zero (length vs))

as-asked : (k q : Nat) (s : Session A)
         → (length (fst (more (k answers-within q) s)) ≡ k) ⊎ (more (k answers-within q) s ≡ paused (D.ticks by-one q (resumed s)))
as-asked k q s = by (D.ending (D.ask-is by-one k q (resumed s)))
  where
  a = Keep.ask by-one k q (resumed s)
  by : (length (Keep.latest (Keep.now′ a)) ≡ k + 0) ⊎ (a ≡ D.ticks by-one q (resumed s)) → _
  by (inl e) = inl (trans (cong (λ m → length (fst m)) (more-is k q s)) (trans (counted a) (trans e (+-zero k))))
  by (inr e) = inr (trans (more-is k q s) (cong paused e))

------------------------------------------------------------------------
-- Any requests: what was given, and what is left

Left : Session A → A → Set
Left s v = Behind (Keep.now′ (resumed s)) v

module _ (first : Nat) (t : Tree A) (rs : List Request) where

  private
    end = snd (serve rs (by-rounds first t))

  -- Each derivation is behind one position that was given or one subtree that is left,
  -- and behind no other.
  accounted : (v ∈ fst (serve rs (by-rounds first t))) ⊎ Left end v ≅ Derivation [] t v
  accounted {v = v} = along (requests by-one (pairs rs) (resumed (by-rounds first t))) (as-requests rs (by-rounds first t)) (D.accounted by-one first zero [] t (pairs rs))
    where
    along : (r : List (List A) × Keep.Search A) → (D.given (fst r) ≡ fst (serve rs (by-rounds first t))) × (snd r ≡ resumed end)
          → (v ∈ D.given (fst r)) ⊎ Behind (Keep.now′ (snd r)) v ≅ Derivation [] t v
          → (v ∈ fst (serve rs (by-rounds first t))) ⊎ Left end v ≅ Derivation [] t v
    along r (e , e′) f = subst (λ vs → (v ∈ vs) ⊎ Left end v ≅ Derivation [] t v) e
      (subst (λ s → (v ∈ _) ⊎ Behind (Keep.now′ s) v ≅ Derivation [] t v) e′ f)

nothing-left : (s : Session A) → Exhausted (state-of s) → Left s v → ⊥
nothing-left (session [] [])      x (inl ())
nothing-left (session [] [])      x (inr (inl ()))
nothing-left (session [] [])      x (inr (inr ()))
nothing-left (session [] (_ ∷ _)) ()
nothing-left (session (_ ∷ _) _)  ()

------------------------------------------------------------------------
-- The certificate

module _ (p : Linked) (first : Nat) (rs : List Request) where

  by-rounds-given : Outcome (Val (ty p))
  by-rounds-given = given rs (by-rounds first (shape p))

  private
    whole : {v : Val (ty p)} → (v ∈ answers by-rounds-given) ⊎ Left (snd (serve rs (by-rounds first (shape p)))) v ≅ Derivation [] (shape p) v
    whole = accounted first (shape p) rs

    none : Exhausted (status by-rounds-given) → {v : Val (ty p)} → Left (snd (serve rs (by-rounds first (shape p)))) v → ⊥
    none x = nothing-left (snd (serve rs (by-rounds first (shape p)))) x

    alone : {B C : Set} → (C → ⊥) → B ≅ B ⊎ C
    alone n = iso inl (λ { (inl b) → b ; (inr c) → ⊥-elim (n c) }) (λ _ → refl) (λ { (inl b) → refl ; (inr c) → ⊥-elim (n c) })

    inl-once : {B C : Set} {a b : B} → _≡_ {A = B ⊎ C} (inl a) (inl b) → a ≡ b
    inl-once {B = B} {C = C} {a = a} e = cong or-a e
      where
      or-a : B ⊎ C → B
      or-a (inl b) = b
      or-a (inr _) = a

  reads : {v : Val (ty p)} → v ∈ answers by-rounds-given → Derivation [] (shape p) v
  reads m = to whole (inl m)

  answers-by-rounds : Answers {ty p} (source p) by-rounds-given
  answers-by-rounds = introduce (link p) reads
    (λ m m′ e → inl-once (trans (sym (from-to whole (inl m))) (trans (cong (from whole) e) (from-to whole (inl m′)))))
    (λ x → alone (none x) ∘≅ whole) (λ _ _ → refl)

  -- Whatever was given so far, also after a stop, has its place in a finished run of any
  -- engine, with the same source derivation. By CA11D.Maps there is only one such map,
  -- and it puts no two positions together.
  to-engine : (e : Engine) (n : Nat) → Exhausted (status (search-by e n (shape p))) → answers-by-rounds ⇒ answers-of e p n
  to-engine e n = into-finished answers-by-rounds (answers-of e p n)

  -- And the other way, once nothing is left. The engine's run may be cut.
  from-engine : Exhausted (status by-rounds-given) → (e : Engine) (n : Nat) → answers-of e p n ⇒ answers-by-rounds
  from-engine x e n = into-finished (answers-of e p n) answers-by-rounds x

  -- When both are finished they have the same answers, each as often.
  same-bag : (e : Engine) (n : Nat) → Exhausted (status by-rounds-given) → Exhausted (status (search-by e n (shape p)))
           → (v : Val (ty p)) → v ∈ answers by-rounds-given ≅ v ∈ answers (search-by e n (shape p))
  same-bag e n = one-bag answers-by-rounds (answers-of e p n)

------------------------------------------------------------------------
-- No answer is out of reach (CA14G.Demand.in-reach, with this step). For each price f
-- there is a limit m, at least f, up to which every answer has been found after the
-- transitions of a search with that limit and at most f more. So what lies to the left
-- counts only as far as the limit goes.
in-reach : (first : Nat) (t : Tree A) (f : Nat)
         → Σ Nat λ m → Σ Nat λ r → (f ≤ m) × (r ≤ f) × D.By by-one [] t m r (resumed (by-rounds first t))
in-reach first t f = D.in-reach by-one [] t first zero f
