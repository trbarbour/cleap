{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30D, the theorems, for any members that each show finitely many things. What a new
-- member shares with the earlier ones is itself a family: for each earlier member, what the two
-- have in common. CA29D's upper limit for that family, with the new member's forest, is the
-- correction. So nothing is counted over tuples here either.
module CA30D.Exact where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Bag using (Discrete ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (# ; _⊕_ ; arrange ; +-mono ; +-comm ; +-zero ; ≤-cancel ; +-cancel ; more)
open import CA13H.Language using (Var ; _⇔_)
open import CA15C.Finite using (size)
open import CA28P.Lists using (Listing ; as-long)
open import CA29D.Exact using (listing-as) renaming (module General to Pairs)
open import CA29D.Forest
open import CA30D.Triples

private variable
  n : Nat

private
  sums : {a a′ b b′ : Nat} → a ≡ a′ → b ≡ b′ → a + b ≡ a′ + b′
  sums refl refl = refl

  both-ways : (a b : Nat) → a ≤ b → b ≤ a → a ≡ b
  both-ways zero    zero    _ _ = refl
  both-ways zero    (suc b) _ ()
  both-ways (suc a) zero    () _
  both-ways (suc a) (suc b) p q = cong suc (both-ways a b p q)

  -- Two inequalities whose sum is an equality are equalities.
  first-tight : (a a′ b b′ : Nat) → a ≤ a′ → b ≤ b′ → a + b ≡ a′ + b′ → a ≡ a′
  first-tight a a′ b b′ p q e = both-ways a a′ p (≤-cancel b a′ a (subst (b + a′ ≤_) (+-comm a b) (subst (b + a′ ≤_) (sym e)
    (subst (_≤ a′ + b′) (+-comm a′ b) (+-mono a′ a′ b b′ (≤-refl a′) q)))))

  second-tight : (a a′ b b′ : Nat) → a ≤ a′ → b ≤ b′ → a + b ≡ a′ + b′ → b ≡ b′
  second-tight a a′ b b′ p q e = first-tight b b′ a a′ q p (trans (+-comm b a) (trans e (+-comm a′ b′)))

  -- What is taken off, from a sum
  up-to : (s p u : Nat) → s ≤ u + p → (s - p) ≤ u
  up-to s       zero    u l = subst (s ≤_) (+-zero u) l
  up-to zero    (suc p) u l = tt
  up-to (suc s) (suc p) u l = up-to s p u (subst (suc s ≤_) (arrange (u ∷ p ∷ 1 ∷ []) (# 0 ⊕ (# 2 ⊕ # 1)) (# 2 ⊕ (# 0 ⊕ # 1)) refl) l)

  less-off : (s t p : Nat) → s ≤ t → (s - p) ≤ (t - p)
  less-off s       t       zero    l = l
  less-off zero    t       (suc p) l = tt
  less-off (suc s) zero    (suc p) ()
  less-off (suc s) (suc t) (suc p) l = less-off s t p l

  take-off : (u p : Nat) → ((u + p) - p) ≡ u
  take-off u zero    = +-zero u
  take-off u (suc p) = trans (cong (_- suc p) (arrange (u ∷ p ∷ 1 ∷ []) (# 0 ⊕ (# 2 ⊕ # 1)) (# 2 ⊕ (# 0 ⊕ # 1)) refl)) (take-off u p)

------------------------------------------------------------------------
-- 1. Fewer triples: some edges are left out

Part : Forest n → Forest n → Set
Part {zero}  _       _        = ⊤
Part {suc n} (F , o) (G , o′) = Part F G × ((o ≡ nothing) ⊎ (o ≡ o′))

Fewer : Plan n → Plan n → Set
Fewer {zero}  _       _       = ⊤
Fewer {suc n} (P , F) (Q , G) = Fewer P Q × Part F G

no-edges : (n : Nat) → Forest n
no-edges zero    = tt
no-edges (suc n) = no-edges n , nothing

no-triples : (n : Nat) → Plan n
no-triples zero    = tt
no-triples (suc n) = no-triples n , no-edges n

none-part : (G : Forest n) → Part (no-edges n) G
none-part {zero}  _       = tt
none-part {suc n} (G , _) = none-part G , inl refl

none-fewer : (Q : Plan n) → Fewer (no-triples n) Q
none-fewer {zero}  _       = tt
none-fewer {suc n} (Q , G) = none-fewer Q , none-part G

------------------------------------------------------------------------
-- 2. The members, as in CA29D

module General {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
               (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
               (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Sums meet number
  open Corrected meet number
  open Pairs d Shows listed meet meet-exact number number-right

  fewer-less : (P Q : Plan n) (xs : Family X n) → Fewer P Q → triples P xs ≤ triples Q xs
  fewer-less {zero}  _       _       _        _       = tt
  fewer-less {suc n} (P , F) (Q , G) (xs , x) (h , k) = +-mono (triples P xs) (triples Q xs) (over F xs x) (over G xs x) (fewer-less P Q xs h) (part-less F G xs k)
    where
    edge-less : {n : Nat} (o o′ : Maybe (Var n)) (xs : Family X n) (y : X) → (o ≡ nothing) ⊎ (o ≡ o′) → with-edge o xs y x ≤ with-edge o′ xs y x
    edge-less o o′ xs y (inl refl) = tt
    edge-less o o′ xs y (inr refl) = ≤-refl (with-edge o xs y x)
    part-less : {n : Nat} (F G : Forest n) (xs : Family X n) → Part F G → over F xs x ≤ over G xs x
    part-less {zero}  _       _        _        _       = tt
    part-less {suc n} (F , o) (G , o′) (xs , y) (h , e) = +-mono (over F xs x) (over G xs x) (with-edge o xs y x) (with-edge o′ xs y x) (part-less F G xs h) (edge-less o o′ xs y e)

  --------------------------------------------------------------------
  -- 3. What the new member has in common with each earlier one is a family, and its edges are
  -- the triples.

  at-met : (xs : Family X n) (x : X) (i : Var n) → at (met-with xs x) i ≡ meet (at xs i) x
  at-met {suc n} (xs , y) x (inl _) = refl
  at-met {suc n} (xs , y) x (inr i) = at-met xs x i

  singles-met : (xs : Family X n) (x : X) → singles (met-with xs x) ≡ with-each xs x
  singles-met {zero}  _        x = refl
  singles-met {suc n} (xs , y) x = cong (_+ number (meet y x)) (singles-met xs x)

  -- The new member is needed only once.
  once : (y z x : X) → number (meet (meet y z) x) ≡ number (meet (meet y x) (meet z x))
  once y z x = trans (sym (met (meet y z) x)) (trans (as-long d (fst L) (fst R) (snd L) (snd R) λ a →
      (λ m → let p , r = fst (meet-exact (meet y z) x a) m ; s , t = fst (meet-exact y z a) p in snd (meet-exact (meet y x) (meet z x) a) (snd (meet-exact y x a) (s , r) , snd (meet-exact z x a) (t , r)))
    , (λ m → let p , q = fst (meet-exact (meet y x) (meet z x) a) m ; s , r = fst (meet-exact y x a) p in snd (meet-exact (meet y z) x a) (snd (meet-exact y z a) (s , fst (fst (meet-exact z x a) q)) , r)))
    (met (meet y x) (meet z x)))
    where
    L = listed (meet (meet y z) x)
    R = listed (meet (meet y x) (meet z x))

  over-met : (G : Forest n) (xs : Family X n) (x : X) → over G xs x ≡ edges G (met-with xs x)
  over-met {zero}  _       _        x = refl
  over-met {suc n} (G , o) (xs , y) x = sums (over-met G xs x) (edge o)
    where
    edge : (o : Maybe (Var n)) → with-edge o xs y x ≡ with-parent o (met-with xs x) (meet y x)
    edge nothing  = refl
    edge (just i) = trans (once (at xs i) y x) (cong (λ z → number (meet z (meet y x))) (sym (at-met xs x i)))

  -- All that is shared with the earlier members, as the union of that family
  shared-union : (xs : Family X n) (x : X) → Listing d (Some (met-with xs x)) (fst (shared xs x))
  shared-union xs x = listing-as d (fst (shared xs x)) (some-met xs x) (snd (shared xs x))

  covers : (G : Forest n) (xs : Family X n) (x : X) → size (fst (shared xs x)) + over G xs x ≤ with-each xs x
  covers G xs x = subst (λ t → size (fst (shared xs x)) + t ≤ with-each xs x) (sym (over-met G xs x))
    (subst (size (fst (shared xs x)) + edges G (met-with xs x) ≤_) (singles-met xs x) (upper G (met-with xs x) (fst (shared xs x)) (shared-union xs x)))

  --------------------------------------------------------------------
  -- 4. The larger lower limit

  private
    -- u, v: the union with and without the new member, k: what is shared, x: the number of the new one
    left : (s x t o : Nat) → (s + x) + (t + o) ≡ (s + t) + (x + o)
    left s x t o = arrange (s ∷ x ∷ t ∷ o ∷ []) ((# 0 ⊕ # 1) ⊕ (# 2 ⊕ # 3)) ((# 0 ⊕ # 2) ⊕ (# 1 ⊕ # 3)) refl

    right : (u p k o v x : Nat) → u + k ≡ v + x → (v + p) + (x + o) ≡ u + (p + (k + o))
    right u p k o v x e = trans (arrange (v ∷ p ∷ x ∷ o ∷ []) ((# 0 ⊕ # 1) ⊕ (# 2 ⊕ # 3)) ((# 0 ⊕ # 2) ⊕ (# 1 ⊕ # 3)) refl)
      (trans (cong (_+ (p + o)) (sym e)) (arrange (u ∷ p ∷ k ∷ o ∷ []) ((# 0 ⊕ # 2) ⊕ (# 1 ⊕ # 3)) (# 0 ⊕ (# 1 ⊕ (# 2 ⊕ # 3))) refl))

    -- The step, as one sum: earlier members, and what is new
    step : (P : Plan n) (G : Forest n) (xs : Family X n) (x : X) (us : List A) → Listing d (Some {suc n} (xs , x)) us →
           (size (fst (union xs)) + pairs xs) + (number x + over G xs x) ≡ size us + (pairs xs + (size (fst (shared xs x)) + over G xs x))
    step P G xs x us U = right (size us) (pairs xs) (size (fst (shared xs x))) (over G xs x) (size (fst (union xs))) (number x) (one-step xs x us U)

  -- members + triples ≤ union + all pairs, for every plan
  lower-corrected : (P : Plan n) (xs : Family X n) (us : List A) → Listing d (Some xs) us → singles xs + triples P xs ≤ size us + pairs xs
  lower-corrected {zero}  _       _        us U = tt
  lower-corrected {suc n} (P , G) (xs , x) us U = subst (_≤ size us + (pairs xs + with-each xs x)) (sym (left (singles xs) (number x) (triples P xs) (over G xs x)))
    (≤-trans ((singles xs + triples P xs) + (number x + over G xs x)) ((size V + pairs xs) + (number x + over G xs x)) (size us + (pairs xs + with-each xs x))
      (+-mono (singles xs + triples P xs) (size V + pairs xs) (number x + over G xs x) (number x + over G xs x) (lower-corrected P xs V (snd (union xs))) (≤-refl (number x + over G xs x)))
      (subst (_≤ size us + (pairs xs + with-each xs x)) (sym (step P G xs x us U))
        (+-mono (size us) (size us) (pairs xs + (K + over G xs x)) (pairs xs + with-each xs x) (≤-refl (size us))
          (+-mono (pairs xs) (pairs xs) (K + over G xs x) (with-each xs x) (≤-refl (pairs xs)) (covers G xs x)))))
    where
    V = fst (union xs)
    K = size (fst (shared xs x))

  -- It is never below CA29D's limit, and never above the number.
  corrected-between : (P : Plan n) (xs : Family X n) (us : List A) → Listing d (Some xs) us → (at-least xs ≤ corrected P xs) × (corrected P xs ≤ size us)
  corrected-between P xs us U = less-off (singles xs) (singles xs + triples P xs) (pairs xs) (subst (singles xs ≤_) (+-comm (triples P xs) (singles xs)) (more (triples P xs) (singles xs)))
    , up-to (singles xs + triples P xs) (pairs xs) (size us) (lower-corrected P xs us U)

  -- Leaving out triples is safe, and lowers the limit or leaves it.
  fewer-lower : (P Q : Plan n) (xs : Family X n) → Fewer P Q → corrected P xs ≤ corrected Q xs
  fewer-lower P Q xs h = less-off (singles xs + triples P xs) (singles xs + triples Q xs) (pairs xs)
    (+-mono (singles xs) (singles xs) (triples P xs) (triples Q xs) (≤-refl (singles xs)) (fewer-less P Q xs h))

  --------------------------------------------------------------------
  -- 5. When it is the number: whenever a member shows `a`, the earlier members that show it are
  -- connected in the forest that this member takes.

  Linked : Plan n → Family X n → A → Set
  Linked {zero}  _       _        a = ⊤
  Linked {suc n} (P , G) (xs , x) a = Linked P xs a × (Shows x a → Connected G xs a)

  met-shows : (xs : Family X n) (x : X) (i : Var n) (a : A) → Shows (at (met-with xs x) i) a ⇔ (Shows (at xs i) a × Shows x a)
  met-shows xs x i a = (λ p → fst (meet-exact (at xs i) x a) (subst (λ y → Shows y a) (at-met xs x i) p)) , λ p → subst (λ y → Shows y a) (sym (at-met xs x i)) (snd (meet-exact (at xs i) x a) p)

  met-connected : (G : Forest n) (xs : Family X n) (x : X) (a : A) → Connected G (met-with xs x) a ⇔ (Shows x a → Connected G xs a)
  met-connected G xs x a = (λ c r colour e k i p q → c colour (λ k i h p q → e k i h (fst (fst (met-shows xs x k a) p)) (fst (fst (met-shows xs x i a) q))) k i (snd (met-shows xs x k a) (p , r)) (snd (met-shows xs x i a) (q , r)))
    , λ c colour e k i p q → c (snd (fst (met-shows xs x k a) p)) colour (λ k′ i′ h p′ q′ → e k′ i′ h (snd (met-shows xs x k′ a) (p′ , snd (fst (met-shows xs x k a) p))) (snd (met-shows xs x i′ a) (q′ , snd (fst (met-shows xs x k a) p))))
        k i (fst (fst (met-shows xs x k a) p)) (fst (fst (met-shows xs x i a) q))

  covers-exactly : (G : Forest n) (xs : Family X n) (x : X) → (size (fst (shared xs x)) + over G xs x ≡ with-each xs x) ⇔ ((a : A) → Shows x a → Connected G xs a)
  covers-exactly G xs x = (λ q a → fst (met-connected G xs x a) (tied-connected G M a (upper-tied G M (fst (shared xs x)) (shared-union xs x) (trans (cong (K +_) (sym (over-met G xs x))) (trans q (sym (singles-met xs x)))) a)))
    , λ h → trans (cong (K +_) (over-met G xs x)) (trans (upper-reached G M (fst (shared xs x)) (shared-union xs x) λ a → connected-tied G M a (snd (met-connected G xs x a) (h a))) (singles-met xs x))
    where
    M = met-with xs x
    K = size (fst (shared xs x))

  corrected-reached : (P : Plan n) (xs : Family X n) (us : List A) → Listing d (Some xs) us → ((a : A) → Linked P xs a) → singles xs + triples P xs ≡ size us + pairs xs
  corrected-reached {zero}  _       _        us U h = sym (trans (+-zero (size us)) (no-members us U))
  corrected-reached {suc n} (P , G) (xs , x) us U h = trans (left (singles xs) (number x) (triples P xs) (over G xs x))
    (trans (cong (_+ (number x + over G xs x)) (corrected-reached P xs (fst (union xs)) (snd (union xs)) (λ a → fst (h a))))
    (trans (step P G xs x us U) (cong (λ k → size us + (pairs xs + k)) (snd (covers-exactly G xs x) λ a → snd (h a)))))

  corrected-linked : (P : Plan n) (xs : Family X n) (us : List A) → Listing d (Some xs) us → singles xs + triples P xs ≡ size us + pairs xs → (a : A) → Linked P xs a
  corrected-linked {zero}  _       _        us U q a = tt
  corrected-linked {suc n} (P , G) (xs , x) us U q a = corrected-linked P xs V (snd (union xs)) earlier a , fst (covers-exactly G xs x) new a
    where
    V = fst (union xs)
    K = size (fst (shared xs x))
    o = over G xs x
    IH : singles xs + triples P xs ≤ size V + pairs xs
    IH = lower-corrected P xs V (snd (union xs))
    -- Both sides have the size of the old union and the new member in common.
    whole : (singles xs + triples P xs) + (K + o) ≡ (size V + pairs xs) + with-each xs x
    whole = +-cancel (size us + number x)
      (trans (arrange (size us ∷ number x ∷ singles xs + triples P xs ∷ K ∷ o ∷ []) ((# 0 ⊕ # 1) ⊕ (# 2 ⊕ (# 3 ⊕ # 4))) ((# 0 ⊕ # 3) ⊕ (# 2 ⊕ (# 1 ⊕ # 4))) refl)
      (trans (sums (one-step xs x us U) (trans (sym (left (singles xs) (number x) (triples P xs) o)) q))
             (arrange (size V ∷ number x ∷ size us ∷ pairs xs ∷ with-each xs x ∷ []) ((# 0 ⊕ # 1) ⊕ (# 2 ⊕ (# 3 ⊕ # 4))) ((# 2 ⊕ # 1) ⊕ ((# 0 ⊕ # 3) ⊕ # 4)) refl)))
    earlier : singles xs + triples P xs ≡ size V + pairs xs
    earlier = first-tight (singles xs + triples P xs) (size V + pairs xs) (K + o) (with-each xs x) IH (covers G xs x) whole
    new : K + o ≡ with-each xs x
    new = second-tight (singles xs + triples P xs) (size V + pairs xs) (K + o) (with-each xs x) IH (covers G xs x) whole

  corrected-exact : (P : Plan n) (xs : Family X n) (us : List A) → Listing d (Some xs) us → (singles xs + triples P xs ≡ size us + pairs xs) ⇔ ((a : A) → Linked P xs a)
  corrected-exact P xs us U = corrected-linked P xs us U , corrected-reached P xs us U

  corrected-right : (P : Plan n) (xs : Family X n) (us : List A) → Listing d (Some xs) us → ((a : A) → Linked P xs a) → corrected P xs ≡ size us
  corrected-right P xs us U h = trans (cong (_- pairs xs) (corrected-reached P xs us U h)) (take-off (size us) (pairs xs))

  --------------------------------------------------------------------
  -- 6. One forest for both limits

  prefixes-linked : (F : Forest n) (xs : Family X n) (a : A) → Connected F xs a → Linked (prefixes F) xs a
  prefixes-linked F xs a c = go F xs (connected-tied F xs a c)
    where
    go : {n : Nat} (F : Forest n) (xs : Family X n) → Tied F xs a → Linked (prefixes F) xs a
    go {zero}  _       _        _       = tt
    go {suc n} (F , o) (xs , x) (h , _) = go F xs h , λ _ → tied-connected F xs a h

  -- The two limits meet just when the upper one is the number. So no tuple is looked at to see it.
  limits-meet : (F : Forest n) (xs : Family X n) (us : List A) → Listing d (Some xs) us → (corrected (prefixes F) xs ≡ at-most F xs) ⇔ ((a : A) → Connected F xs a)
  limits-meet F xs us U = (λ q → fst (upper-exact F xs us U) (both-ways (size us) (at-most F xs) (snd (between F xs us U)) (subst (_≤ size us) q (snd (corrected-between (prefixes F) xs us U)))))
    , λ h → trans (corrected-right (prefixes F) xs us U λ a → prefixes-linked F xs a (h a)) (snd (upper-exact F xs us U) h)
