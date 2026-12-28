{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32C, the theorem about the hunt: it says what CA31C's hunt says, for every tree,
-- list of keys, guide and number of probes. The same of the three outcomes, with the same
-- probes left, and the same path, key by key. All that waits in the line is the same too, in
-- the same order.
module CA32C.Same where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (ID; Decisions; decided; sameID; Tree; ret; choice; fail; _≤_)
open import CA12H.Origins using (sameID-sym)
open import CA15E.Assignments using (Assignment)
open import CA15E.Prune using (add)
open import CA18B.Justified using (Coveredᵀ)
open import CA19G.Index using (Index; insert; find; find-insert; first)
open import CA22L.Cost using (Once; price)
open import CA27B.Numbers using (go-on; right-if-open)
open import CA29S.Exact using (Path-for)
open import CA30C.Path using (bits; follow; same-decision)
open import CA31C.Hunt as Hunt using (Part; part; There; Some; Probe; hit; passed; further; beside; ways; a-path; Reply)
open import CA32C.Indexed as Indexed using (Place; place; Come; to-path; past; Says; path; none; stopped; known; and-other)

private variable
  A X Y : Set

------------------------------------------------------------------------
-- 1. An index knows what a list of decisions says.

Knows-as : Index Bool → Decisions → Set
Knows-as t δ = (i : ID) → known i t ≡ decided i δ

one-more : (t : Index Bool) (δ : Decisions) → Knows-as t δ → (j : ID) (b : Bool) → Knows-as (insert j b t) ((j , b) ∷ δ)
one-more t δ h j b i = trans (cong first (find-insert j i b t)) by
  where
  by : first (add (sameID j i) b (find i t)) ≡ decided i ((j , b) ∷ δ)
  by rewrite sameID-sym j i with sameID i j
  ... | true  = refl
  ... | false = h i

------------------------------------------------------------------------
-- 2. One probe

module _ {A : Set} (js : List ID) (once : Once js) (g : Assignment) where

  private
    P = Part {A = A} js once 0 g

  Same-part : Place A → P → Set
  Same-part (place t T p) (part δ T′ p′ _ _) = Knows-as t δ × ((T ≡ T′) × (p ≡ p′))

  Same-line : List (Place A) → List P → Set
  Same-line []       []         = ⊤
  Same-line (o ∷ os) (o′ ∷ os′) = Same-part o o′ × Same-line os os′
  Same-line _        _          = ⊥

  same-++ : (os ps : List (Place A)) (os′ ps′ : List P) → Same-line os os′ → Same-line ps ps′ → Same-line (os ++ ps) (os′ ++ ps′)
  same-++ []       ps []         ps′ h        q = q
  same-++ (o ∷ os) ps (o′ ∷ os′) ps′ (h , hs) q = h , same-++ os ps os′ ps′ hs q
  same-++ []       ps (_ ∷ _)    ps′ ()       q
  same-++ (_ ∷ _)  ps []         ps′ ()       q

  Somewhere : List P → Set
  Somewhere = Some {A = A} js once 0 g

  -- The path of whichever part it is in
  its-path : (os : List P) → Somewhere os → Assignment
  its-path (o ∷ os) (inl x) = fst x
  its-path (o ∷ os) (inr s) = its-path os s

  -- `at` reads the path off what a probe found. A path in a part that was left open is a path
  -- of the whole, with the same bits.
  Same-come : (X → Assignment) → {n : Nat} → Come A → Probe {A = A} js once 0 g X n → Set
  Same-come at (to-path t) (hit x)            = (i : ID) → follow t i ≡ at x i
  Same-come at (past os)   (passed os′ _ b _) = Same-line os os′ × ((s : Somewhere os′) (i : ID) → its-path os′ s i ≡ at (b s) i)
  Same-come at _           _                  = ⊥

  private
    There-in = There {A = A} js once 0 g

    further-same : (at : X → Assignment) (at′ : Y → Assignment) (a n : Nat) (h : a ≤ n) (to : X → Y) (from : Y → X) → ((x : X) (i : ID) → at x i ≡ at′ (to x) i)
                 → (c : Come A) (p : Probe {A = A} js once 0 g X a) → Same-come at c p → Same-come at′ c (further {A = A} js once 0 g a n h to from p)
    further-same at at′ a n h to from e (to-path t) (hit x)          s       = λ i → trans (s i) (e x i)
    further-same at at′ a n h to from e (past os)   (passed _ _ b _) (s , w) = s , λ q i → trans (w q i) (e (b q) i)
    further-same at at′ a n h to from e (to-path t) (passed _ _ _ _) ()
    further-same at at′ a n h to from e (past os)   (hit x)          ()

    beside-same : (at : X → Assignment) (at′ : Y → Assignment) (o : Place A) (o′ : P) → Same-part o o′ → (a n : Nat) (h : ways (Part.below o′) + a ≤ n)
                  (to : X → Y) (other : There-in o′ → Y) (from : Y → There-in o′ ⊎ X) → ((x : X) (i : ID) → at x i ≡ at′ (to x) i) → ((x : There-in o′) (i : ID) → fst x i ≡ at′ (other x) i)
                → (c : Come A) (p : Probe {A = A} js once 0 g X a) → Same-come at c p → Same-come at′ (and-other g o c) (beside {A = A} js once 0 g o′ a n h to other from p)
    beside-same at at′ o o′ z a n h to other from e e′ (to-path t) (hit x)          s       = λ i → trans (s i) (e x i)
    beside-same at at′ o o′ z a n h to other from e e′ (past os)   (passed _ _ b _) (s , w) = (z , s) , λ { (inl x) i → e′ x i ; (inr q) i → trans (w q i) (e (b q) i) }
    beside-same at at′ o o′ z a n h to other from e e′ (to-path t) (passed _ _ _ _) ()
    beside-same at at′ o o′ z a n h to other from e e′ (past os)   (hit x)          ()

  -- This goes the way of `probe`. The two lookups meet in `walk`.
  probe-same  : (t : Index Bool) (δ : Decisions) → Knows-as t δ → (T : Tree A) (p : Nat) (k : Coveredᵀ js T) (q : price js δ ≡ p)
              → Same-come fst (Indexed.probe g t T p) (Hunt.probe js once 0 g δ T p k q)
  chosen-same : (c : Maybe Bool) (t : Index Bool) (δ : Decisions) → Knows-as t δ → (i : ID) (l r : Tree A) (m : Nat) (o : decided i δ ≡ c) (k : Coveredᵀ js (choice i l r)) (q : price js δ ≡ suc m)
              → Same-come fst (Indexed.chosen g c t i l r m) (Hunt.chosen js once 0 g c δ i l r m o k q)
  guided-same : (b : Bool) (t : Index Bool) (δ : Decisions) → Knows-as t δ → (i : ID) (l r : Tree A) (m : Nat) (o : decided i δ ≡ nothing) (k : Coveredᵀ js (choice i l r)) (q : price js δ ≡ suc m)
              → Same-come fst (Indexed.guided g b t i l r m) (Hunt.guided js once 0 g b δ i l r m o k q)
  probe-same t δ h T              zero    k q = λ i → cong right-if-open (h i)
  probe-same t δ h (ret v)        (suc m) k q = tt , λ ()
  probe-same t δ h fail           (suc m) k q = tt , λ ()
  probe-same t δ h (choice i l r) (suc m) k q =
    subst (λ c → Same-come fst (Indexed.chosen g c t i l r m) (Hunt.chosen js once 0 g (decided i δ) δ i l r m refl k q)) (sym (h i))
      (chosen-same (decided i δ) t δ h i l r m refl k q)
  chosen-same (just false) t δ h i l r m o (_ , kl , _) q = further-same fst fst _ _ _ _ _ (λ _ _ → refl) (Indexed.probe g t l (suc m)) (Hunt.probe js once 0 g δ l (suc m) kl q) (probe-same t δ h l (suc m) kl q)
  chosen-same (just true)  t δ h i l r m o (_ , _ , kr) q = further-same fst fst _ _ _ _ _ (λ _ _ → refl) (Indexed.probe g t r (suc m)) (Hunt.probe js once 0 g δ r (suc m) kr q) (probe-same t δ h r (suc m) kr q)
  chosen-same nothing      t δ h i l r m o k            q = guided-same (g i) t δ h i l r m o k q
  guided-same false t δ h i l r m o (_ , kl , _) q = beside-same fst fst (place (insert i true t) r m) _ (one-more t δ h i true , refl , refl) _ _ _ _ _ _ (λ _ _ → refl) (λ _ _ → refl)
    (Indexed.probe g (insert i false t) l m) (Hunt.probe js once 0 g ((i , false) ∷ δ) l m kl _) (probe-same (insert i false t) ((i , false) ∷ δ) (one-more t δ h i false) l m kl _)
  guided-same true  t δ h i l r m o (_ , _ , kr) q = beside-same fst fst (place (insert i false t) l m) _ (one-more t δ h i false , refl , refl) _ _ _ _ _ _ (λ _ _ → refl) (λ _ _ → refl)
    (Indexed.probe g (insert i true t) r m) (Hunt.probe js once 0 g ((i , true) ∷ δ) r m kr _) (probe-same (insert i true t) ((i , true) ∷ δ) (one-more t δ h i true) r m kr _)

  ------------------------------------------------------------------------
  -- 3. The hunt

  -- What the two hunts say of a line: the same outcome, with the same number of probes left.
  -- A path that the index gives is one of the line.
  Same-says : (os′ : List P) → Says → Reply (Somewhere os′) → Set
  Same-says os′ (path t n) (a-path _ n′)    = (n ≡ n′) × (Σ (Somewhere os′) λ s → (i : ID) → follow t i ≡ its-path os′ s i)
  Same-says os′ (none n)   (Hunt.none _ n′) = n ≡ n′
  Same-says os′ stopped    Hunt.stopped     = ⊤
  Same-says os′ _          _                = ⊥

  -- It is the path that CA31C's probe finds first.
  Finds : Nat → List P → Index Bool → Set
  Finds-by : {n : Nat} → Nat → List P → Index Bool → Probe {A = A} js once 0 g X n → (X → Assignment) → Set
  Finds n       []                    t = ⊥
  Finds zero    (_ ∷ _)               t = ⊥
  Finds (suc n) (part δ T p k q ∷ os) t = Finds-by n os t (Hunt.probe js once 0 g δ T p k q) fst
  Finds-by n os t (hit x)             at = (i : ID) → follow t i ≡ at x i
  Finds-by n os t (passed left _ _ _) at = Finds n (os ++ left) t

  private
    of-both : (os left : List P) (s : Somewhere (os ++ left)) → (Σ (Somewhere os) λ s′ → (i : ID) → its-path (os ++ left) s i ≡ its-path os s′ i)
                                                              ⊎ (Σ (Somewhere left) λ s′ → (i : ID) → its-path (os ++ left) s i ≡ its-path left s′ i)
    of-both []       left s       = inr (s , λ _ → refl)
    of-both (o ∷ os) left (inl x) = inl (inl x , λ _ → refl)
    of-both (o ∷ os) left (inr s) = by (of-both os left s)
      where
      by : _ → _
      by (inl (s′ , h)) = inl (inr s′ , h)
      by (inr w)        = inr w

    carried-same : (os′ ps′ : List P) (to : Somewhere ps′ → Somewhere os′) (from : Somewhere os′ → Somewhere ps′)
                 → ((s : Somewhere ps′) → Σ (Somewhere os′) λ s′ → (i : ID) → its-path ps′ s i ≡ its-path os′ s′ i)
                 → (s : Says) (a : Reply (Somewhere ps′)) → Same-says ps′ s a → Same-says os′ s (Hunt.carried to from a)
    carried-same os′ ps′ to from e (path t n) (a-path _ _)    (q , s , h) = q , fst (e s) , λ i → trans (h i) (snd (e s) i)
    carried-same os′ ps′ to from e (none n)   (Hunt.none _ _) h           = h
    carried-same os′ ps′ to from e stopped    Hunt.stopped    h           = tt
    carried-same os′ ps′ to from e (path t n) (Hunt.none _ _) ()
    carried-same os′ ps′ to from e (path t n) Hunt.stopped    ()
    carried-same os′ ps′ to from e (none n)   (a-path _ _)    ()
    carried-same os′ ps′ to from e (none n)   Hunt.stopped    ()
    carried-same os′ ps′ to from e stopped    (a-path _ _)    ()
    carried-same os′ ps′ to from e stopped    (Hunt.none _ _) ()

  hunt-same : (n : Nat) (os : List (Place A)) (os′ : List P) → Same-line os os′ → Same-says os′ (Indexed.hunt g n os) (Hunt.hunt js once 0 g n os′)
  hunt-same n       []       []         h = refl
  hunt-same n       []       (_ ∷ _)    ()
  hunt-same n       (_ ∷ _)  []         ()
  hunt-same zero    (_ ∷ _)  (_ ∷ _)    h = tt
  hunt-same (suc n) (place t T p ∷ os) (o′@(part δ .T .p k q) ∷ os′) ((h , refl , refl) , hs) =
    by (Indexed.probe g t T p) (Hunt.probe js once 0 g δ T p k q) (probe-same t δ h T p k q)
    where
    by : (c : Come A) (x : Probe {A = A} js once 0 g (There-in o′) (ways T)) → Same-come fst c x → Same-says (o′ ∷ os′) (Indexed.next g n os c) (Hunt.next js once 0 g n o′ os′ x)
    by (to-path t′) (hit x)             s       = refl , inl x , s
    by (past left)  (passed left′ f b _) (s , w) = carried-same (o′ ∷ os′) (os′ ++ left′) _ _ back (Indexed.hunt g n (os ++ left)) (Hunt.hunt js once 0 g n (os′ ++ left′))
      (hunt-same n (os ++ left) (os′ ++ left′) (same-++ os left os′ left′ hs s))
      where
      back : (s : Somewhere (os′ ++ left′)) → Σ (Somewhere (o′ ∷ os′)) λ s′ → (i : ID) → its-path (os′ ++ left′) s i ≡ its-path (o′ ∷ os′) s′ i
      back s = on (of-both os′ left′ s)
        where
        on : _ → _
        on (inl (s′ , h)) = inr s′ , h
        on (inr (s′ , h)) = inl (b s′) , λ i → trans (h i) (w s′ i)
    by (to-path _) (passed _ _ _ _) ()
    by (past _)    (hit _)          ()

  first-found : (n : Nat) (os : List (Place A)) (os′ : List P) → Same-line os os′ → (t : Index Bool) (l : Nat) → Indexed.hunt g n os ≡ path t l → Finds n os′ t
  first-found n       []       []         h t l ()
  first-found n       []       (_ ∷ _)    ()
  first-found n       (_ ∷ _)  []         ()
  first-found zero    (_ ∷ _)  (_ ∷ _)    h t l ()
  first-found (suc n) (place t T p ∷ os) (o′@(part δ .T .p k q) ∷ os′) ((h , refl , refl) , hs) t′ l e =
    by (Indexed.probe g t T p) (Hunt.probe js once 0 g δ T p k q) (probe-same t δ h T p k q) e
    where
    by : (c : Come A) (x : Probe {A = A} js once 0 g (There-in o′) (ways T)) → Same-come fst c x → Indexed.next g n os c ≡ path t′ l → Finds-by n os′ t′ x fst
    by (to-path u) (hit x)              s       e = subst (λ u → (i : ID) → follow u i ≡ fst x i) (cong found e) s
      where
      found : Says → Index Bool
      found (path u _) = u
      found (none _)   = u
      found stopped    = u
    by (past left) (passed left′ _ _ _) (s , _) e = first-found n (os ++ left) (os′ ++ left′) (same-++ os left os′ left′ hs s) t′ l e
    by (to-path _) (passed _ _ _ _) ()
    by (past _)    (hit _)          ()
