{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26K: what a client has to remember between two amounts of fuel, for CA11H's
-- generated `change`, x + 2 y = t. The client has received some first part of the answers,
-- perhaps not all that its fuel paid for. The next reply is asked for in one of two ways:
-- by an absolute limit of fuel, or by a grant that is added to the fuel so far.
module CA26K.Remember where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (Outcome; outcome; answers; Status; status; cut; exhausted; _≤_; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA11H.Workload using (tied; result)
open import CA13D.Arithmetic
open import CA13D.Draws using (ended)
open import CA13D.General using (size; covered)
open import CA13D.Tied using (change-ends)
open import CA24G.Runs using (front; within)
open import CA24G.Price using (line; price)
open import CA24G.Change using (change-answers; is-request)

------------------------------------------------------------------------
-- Lists

skip : {A : Set} → Nat → List A → List A
skip zero    vs       = vs
skip (suc n) []       = []
skip (suc n) (v ∷ vs) = skip n vs

-- `ds` is a first part of `vs`.
Begins : {A : Set} → List A → List A → Set
Begins ds vs = Σ (List _) λ es → ds ++ es ≡ vs

private
  ++-assoc : {A : Set} (us vs ws : List A) → (us ++ vs) ++ ws ≡ us ++ (vs ++ ws)
  ++-assoc []       vs ws = refl
  ++-assoc (u ∷ us) vs ws = cong (u ∷_) (++-assoc us vs ws)

  size-++ : {A : Set} (us vs : List A) → size (us ++ vs) ≡ size us + size vs
  size-++ []       vs = refl
  size-++ (u ∷ us) vs = cong suc (size-++ us vs)

  skip-part : {A : Set} (us vs : List A) → skip (size us) (us ++ vs) ≡ vs
  skip-part []       vs = refl
  skip-part (u ∷ us) vs = skip-part us vs

  -- A test that passes more goes on for longer.
  front-grows : {A : Set} (p q : A → Bool) → ((v : A) → p v ≡ true → q v ≡ true) → (vs : List A) → Begins (front p vs) (front q vs)
  front-grows p q h []       = [] , refl
  front-grows p q h (v ∷ vs) = by (p v) refl
    where
    by : (d : Bool) → p v ≡ d → Begins (choose d (v ∷ front p vs) []) (choose (q v) (v ∷ front q vs) [])
    by true  e = subst (λ d → Begins (v ∷ front p vs) (choose d (v ∷ front q vs) [])) (sym (h v e)) (on (front-grows p q h vs))
      where
      on : Begins (front p vs) (front q vs) → Begins (v ∷ front p vs) (v ∷ front q vs)
      on (es , e) = es , cong (v ∷_) e
    by false e = choose (q v) (v ∷ front q vs) [] , refl

  same-part : {A : Set} (ds es us vs : List A) → ds ++ us ≡ es ++ vs → size ds ≡ size es → ds ≡ es
  same-part []       []       us vs e k = refl
  same-part []       (_ ∷ _)  us vs e ()
  same-part (_ ∷ _)  []       us vs e ()
  same-part (d ∷ ds) (g ∷ es) us vs e k = trans (cong (_∷ ds) (cong (head d) e)) (cong (g ∷_) (same-part ds es us vs (cong tail e) (cong less k)))
    where
    head : {A : Set} → A → List A → A
    head z []      = z
    head z (v ∷ _) = v
    tail : {A : Set} → List A → List A
    tail []       = []
    tail (_ ∷ vs) = vs
    less : Nat → Nat
    less zero    = zero
    less (suc n) = n

-- Are the first rows of `vs` those of `ds`?
_is_ : Nat → Nat → Bool
zero  is zero  = true
zero  is suc n = false
suc m is zero  = false
suc m is suc n = m is n

same-row : Nat × Nat → Nat × Nat → Bool
same-row (x , y) (x′ , y′) = choose (x is x′) (y is y′) false

begins : List (Nat × Nat) → List (Nat × Nat) → Bool
begins []       vs       = true
begins (d ∷ ds) []       = false
begins (d ∷ ds) (v ∷ vs) = choose (same-row d v) (begins ds vs) false

private
  same-right : (m n : Nat) → (m is n) ≡ true → m ≡ n
  same-right zero    zero    e = refl
  same-right zero    (suc n) ()
  same-right (suc m) zero    ()
  same-right (suc m) (suc n) e = cong suc (same-right m n e)

  same-self : (n : Nat) → (n is n) ≡ true
  same-self zero    = refl
  same-self (suc n) = same-self n

  both : (d e : Bool) → choose d e false ≡ true → (d ≡ true) × (e ≡ true)
  both true  e h = refl , h
  both false e ()

  row-right : (d v : Nat × Nat) → same-row d v ≡ true → d ≡ v
  row-right (x , y) (x′ , y′) h = by (both (x is x′) (y is y′) h)
    where
    by : ((x is x′) ≡ true) × ((y is y′) ≡ true) → (x , y) ≡ (x′ , y′)
    by (e , e′) = trans (cong (_, y) (same-right x x′ e)) (cong (x′ ,_) (same-right y y′ e′))

  row-self : (d : Nat × Nat) → same-row d d ≡ true
  row-self (x , y) = trans (cong (λ h → choose h (y is y) false) (same-self x)) (same-self y)

  begins-right : (ds vs : List (Nat × Nat)) → begins ds vs ≡ true → Begins ds vs
  begins-right []       vs       h = vs , refl
  begins-right (d ∷ ds) []       ()
  begins-right (d ∷ ds) (v ∷ vs) h = by (both (same-row d v) (begins ds vs) h)
    where
    by : (same-row d v ≡ true) × (begins ds vs ≡ true) → Begins (d ∷ ds) (v ∷ vs)
    by (e , e′) = onto (begins-right ds vs e′)
      where
      onto : Begins ds vs → Begins (d ∷ ds) (v ∷ vs)
      onto (es , k) = es , trans (cong (_∷ (ds ++ es)) (row-right d v e)) (cong (v ∷_) k)

  begins-all : (ds es : List (Nat × Nat)) → begins ds (ds ++ es) ≡ true
  begins-all []       es = refl
  begins-all (d ∷ ds) es = trans (cong (λ h → choose h (begins ds (ds ++ es)) false) (row-self d)) (begins-all ds es)

module _ (t b c : Nat) where

  found : Nat → Outcome (Nat × Nat)
  found = result tied t b c

  -- What a client that has received n answers is told under the fuel `limit`
  reply : (n limit : Nat) → Outcome (Nat × Nat)
  reply n limit = outcome (skip n (answers (found limit))) (status (found limit))

  -- With more fuel the answers go on where they ended.
  goes-on : (f f′ : Nat) → f ≤ f′ → Begins (answers (found f)) (answers (found f′))
  goes-on f f′ l = subst (λ vs → Begins vs (answers (found f′))) (sym (change-answers t b c f))
    (subst (Begins (front (within (price b c) f) (line 1 t b c))) (sym (change-answers t b c f′))
      (front-grows (within (price b c) f) (within (price b c) f′) more-fuel (line 1 t b c)))
    where
    more-fuel : (v : Nat × Nat) → (price b c v ≤ᵇ f) ≡ true → (price b c v ≤ᵇ f′) ≡ true
    more-fuel v e = test-true (price b c v) f′ (≤-trans (price b c v) f f′ (subst (Means (price b c v) f) e (tested (price b c v) f)) l)

  ----------------------------------------------------------------------
  -- 1. An absolute limit: the number of answers received is enough.

  -- The invariant. The client has a first part of what its fuel paid for.
  Received : Nat → List (Nat × Nat) → Set
  Received f ds = Begins ds (answers (found f))

  received-later : (f f′ : Nat) → f ≤ f′ → (ds : List (Nat × Nat)) → Received f ds → Received f′ ds
  received-later f f′ l ds (es , e) = by (goes-on f f′ l)
    where
    by : Begins (answers (found f)) (answers (found f′)) → Received f′ ds
    by (us , e′) = es ++ us , trans (sym (++-assoc ds es us)) (trans (cong (_++ us) e) e′)

  -- The old fuel occurs in the invariant and in the condition, and not in the reply.
  count-enough : (f limit : Nat) → f ≤ limit → (ds : List (Nat × Nat)) → Received f ds → ds ++ answers (reply (size ds) limit) ≡ answers (found limit)
  count-enough f limit l ds r = by (received-later f limit l ds r)
    where
    by : Received limit ds → ds ++ skip (size ds) (answers (found limit)) ≡ answers (found limit)
    by (es , e) = trans (cong (λ vs → ds ++ skip (size ds) vs) (sym e)) (trans (cong (ds ++_) (skip-part ds es)) e)

  -- If all of it is read, the invariant holds again.
  read-all : (f limit : Nat) → f ≤ limit → (ds : List (Nat × Nat)) → Received f ds → Received limit (ds ++ answers (reply (size ds) limit))
  read-all f limit l ds r = [] , trans (nothing-more _) (count-enough f limit l ds r)
    where
    nothing-more : {A : Set} (vs : List A) → vs ++ [] ≡ vs
    nothing-more []       = refl
    nothing-more (v ∷ vs) = cong (v ∷_) (nothing-more vs)

  -- The same if the client stops within the reply
  read-part : (f limit : Nat) → f ≤ limit → (ds es : List (Nat × Nat)) → Received f ds → Begins es (answers (reply (size ds) limit)) → Received limit (ds ++ es)
  read-part f limit l ds es r (us , e) = us , trans (++-assoc ds es us) (trans (cong (ds ++_) e) (count-enough f limit l ds r))

  -- Nothing smaller will do: whatever the client remembers, if the next replies under one
  -- limit are right for two first parts and are the same, then the parts have one size.
  count-needed : (limit : Nat) (ds es us : List (Nat × Nat)) → ds ++ us ≡ answers (found limit) → es ++ us ≡ answers (found limit) → size ds ≡ size es
  count-needed limit ds es us e e′ = +-cancel (size us) (trans (+-comm (size us) (size ds)) (trans (trans (sym (size-++ ds us))
    (trans (cong size (trans e (sym e′))) (size-++ es us))) (+-comm (size es) (size us))))

  -- So a memory `keep` that is enough for the next answers tells the number received.
  any-memory : {M : Set} (keep : (f : Nat) → List (Nat × Nat) → M) (next : M → Nat → List (Nat × Nat))
             → ((f limit : Nat) → f ≤ limit → (ds : List (Nat × Nat)) → Received f ds → ds ++ next (keep f ds) limit ≡ answers (found limit))
             → (f f′ : Nat) (ds es : List (Nat × Nat)) → Received f ds → Received f′ es → keep f ds ≡ keep f′ es → size ds ≡ size es
  any-memory keep next right f f′ ds es r r′ k = count-needed (f + f′) ds es (next (keep f ds) (f + f′))
    (right f (f + f′) (subst (f ≤_) (+-comm f′ f) (more f′ f)) ds r)
    (trans (cong (λ m → es ++ next m (f + f′)) k) (right f′ (f + f′) (more f f′) es r′))

  ----------------------------------------------------------------------
  -- 2. A grant: the fuel so far is needed too, up to b + c.

  granted : (n f g : Nat) → Outcome (Nat × Nat)
  granted n f g = reply n (f + g)

  private
    differ : exhausted ≡ cut → ⊥
    differ ()

    -- The lesser fuel is still cut when the greater one has ended the search.
    earlier : (f f′ : Nat) → suc f ≤ f′ → f′ ≤ b + c → ((g : Nat) → status (found (f + g)) ≡ status (found (f′ + g))) → ⊥
    earlier f f′ l k same = differ (trans (sym ended-now) (trans (sym (same g)) still-cut))
      where
      g : Nat
      g = (b + c) - f′
      full : f′ + g ≡ b + c
      full = restores (b + c) f′ k
      ended-now : status (found (f′ + g)) ≡ exhausted
      ended-now = trans (change-ends t b c (f′ + g)) (cong ended (test-true (b + c) (f′ + g) (reflexive (sym full))))
      still-cut : status (found (f + g)) ≡ cut
      still-cut = trans (change-ends t b c (f + g)) (cong ended (test-false (b + c) (f + g) (subst (suc (f + g) ≤_) full (+-mono (suc f) f′ g g l (≤-refl g)))))

    either : (f f′ : Nat) → (f ≡ f′) ⊎ ((suc f ≤ f′) ⊎ (suc f′ ≤ f))
    either f f′ = by (f ≤ᵇ f′) (tested f f′)
      where
      by : (d : Bool) → Means f f′ d → (f ≡ f′) ⊎ ((suc f ≤ f′) ⊎ (suc f′ ≤ f))
      by false l = inr (inr l)
      by true  l = sort (splits f f′ l)
        where
        sort : (f ≡ f′) ⊎ (suc f ≤ f′) → (f ≡ f′) ⊎ ((suc f ≤ f′) ⊎ (suc f′ ≤ f))
        sort (inl e) = inl e
        sort (inr s) = inr (inl s)

  -- For every query, two amounts of fuel up to b + c are told apart by the status alone.
  fuel-needed : (f f′ : Nat) → f ≤ b + c → f′ ≤ b + c → ((g : Nat) → status (found (f + g)) ≡ status (found (f′ + g))) → f ≡ f′
  fuel-needed f f′ k k′ same = by (either f f′)
    where
    by : (f ≡ f′) ⊎ ((suc f ≤ f′) ⊎ (suc f′ ≤ f)) → f ≡ f′
    by (inl e)       = e
    by (inr (inl l)) = ⊥-elim (earlier f f′ l k′ same)
    by (inr (inr l)) = ⊥-elim (earlier f′ f l k λ g → sym (same g))

  -- From b + c on nothing changes any more.
  full-same : (f f′ : Nat) → b + c ≤ f → b + c ≤ f′ → found f ≡ found f′
  full-same f f′ l l′ = trans (is-request t b c f) (trans (covered 1 t b c f l) (sym (trans (is-request t b c f′) (covered 1 t b c f′ l′))))

  -- The fuel so far, but no more than b + c, and the number received are enough.
  fuel-enough : (n f g : Nat) → granted n f g ≡ granted n (smaller f (b + c)) g
  fuel-enough n f g = cong (λ o → outcome (skip n (answers o)) (status o)) (by (f ≤ᵇ (b + c)) (tested f (b + c)))
    where
    by : (d : Bool) → Means f (b + c) d → found (f + g) ≡ found (choose d f (b + c) + g)
    by true  l = refl
    by false l = full-same (f + g) ((b + c) + g)
      (≤-trans (b + c) f (f + g) (≤-trans (b + c) (suc (b + c)) f (≤-step (b + c)) l) (subst (f ≤_) (+-comm g f) (more g f)))
      (subst (b + c ≤_) (+-comm g (b + c)) (more g (b + c)))
      where
      ≤-step : (n : Nat) → n ≤ suc n
      ≤-step n = more 1 n

  -- And both parts are needed. A memory that is enough for the replies to every grant tells
  -- the fuel so far, up to b + c, and the number received.
  grant-memory : {M : Set} (keep : (f : Nat) → List (Nat × Nat) → M) (next : M → Nat → Outcome (Nat × Nat))
               → ((f g : Nat) (ds : List (Nat × Nat)) → Received f ds → (ds ++ answers (next (keep f ds) g) ≡ answers (found (f + g))) × (status (next (keep f ds) g) ≡ status (found (f + g))))
               → (f f′ : Nat) (ds es : List (Nat × Nat)) → Received f ds → Received f′ es → keep f ds ≡ keep f′ es
               → (smaller f (b + c) ≡ smaller f′ (b + c)) × (size ds ≡ size es)
  grant-memory keep next right f f′ ds es r r′ k = same-fuel , count-needed (f + 0) ds es (answers (next (keep f ds) 0)) (fst (right f 0 ds r))
      (trans (cong (λ m → es ++ answers (next m 0)) k) (trans (fst (right f′ 0 es r′)) (cong answers (sym same-found))))
    where
    capped : (n : Nat) → smaller n (b + c) ≤ b + c
    capped n = by (n ≤ᵇ (b + c)) (tested n (b + c))
      where
      by : (d : Bool) → Means n (b + c) d → choose d n (b + c) ≤ b + c
      by true  l = l
      by false l = ≤-refl (b + c)
    at-cap : (n g : Nat) → found (n + g) ≡ found (smaller n (b + c) + g)
    at-cap n g = fuel-enough 0 n g
    same-status : (g : Nat) → status (found (f + g)) ≡ status (found (f′ + g))
    same-status g = trans (sym (snd (right f g ds r))) (trans (cong (λ m → status (next m g)) k) (snd (right f′ g es r′)))
    same-fuel : smaller f (b + c) ≡ smaller f′ (b + c)
    same-fuel = fuel-needed (smaller f (b + c)) (smaller f′ (b + c)) (capped f) (capped f′)
      λ g → trans (cong status (sym (at-cap f g))) (trans (same-status g) (cong status (at-cap f′ g)))
    same-found : found (f + 0) ≡ found (f′ + 0)
    same-found = trans (at-cap f 0) (trans (cong (λ n → found (n + 0)) same-fuel) (sym (at-cap f′ 0)))

  -- If the client has read all that its fuel paid for, the fuel gives the number.
  fuel-gives-count : (f : Nat) (ds : List (Nat × Nat)) → ds ≡ answers (found f) → size ds ≡ size (answers (found f))
  fuel-gives-count f ds e = cong size e

  ----------------------------------------------------------------------
  -- 3. What the number can and can't confirm

  -- For a client that keeps the invariant the number names the rows.
  number-names-rows : (f : Nat) (ds es : List (Nat × Nat)) → Received f ds → Received f es → size ds ≡ size es → ds ≡ es
  number-names-rows f ds es (us , e) (vs , e′) k = same-part ds es us vs (trans e (sym e′)) k

  -- Too many for the limit proves a mistake. The converse fails: CA26K.Controls.
  not-too-many : (f limit : Nat) → f ≤ limit → (ds : List (Nat × Nat)) → Received f ds → size ds ≤ size (answers (found limit))
  not-too-many f limit l ds r = by (received-later f limit l ds r)
    where
    by : Received limit ds → size ds ≤ size (answers (found limit))
    by (es , e) = subst (size ds ≤_) (trans (+-comm (size es) (size ds)) (trans (sym (size-++ ds es)) (cong size e))) (more (size es) (size ds))

  -- With the rows and the old fuel the invariant can be tested, exactly.
  valid : Nat → List (Nat × Nat) → Bool
  valid f ds = begins ds (answers (found f))

  valid-right : (f : Nat) (ds : List (Nat × Nat)) → valid f ds ≡ true → Received f ds
  valid-right f ds = begins-right ds (answers (found f))

  valid-all : (f : Nat) (ds : List (Nat × Nat)) → Received f ds → valid f ds ≡ true
  valid-all f ds (es , e) = trans (cong (begins ds) (sym e)) (begins-all ds es)
