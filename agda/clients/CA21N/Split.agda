{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21N, the check. `split e` goes through the bindings and calls of `e` to a pair, and
-- keeps for every variable from which draws its value can come. It says yes if the two fields
-- have no draw in common. It reads the source term and nothing else: no supply, no tree and no
-- lifted program. The theorem is for every program that translates `e`.
module CA21N.Split where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime
open import Kics.Supplies using (_occurs-in_)
open import Kics.Types
open import Meaning.Demand hiding (join)
open import Link.Read
open import Link.Translate
open import CA21N.Origin

------------------------------------------------------------------------
-- A set of the draws that were met so far, the newest first

Draws : Nat → Set
Draws zero    = ⊤
Draws (suc k) = Draws k × Bool

none-of : (k : Nat) → Draws k
none-of zero    = tt
none-of (suc k) = none-of k , false

together : (k : Nat) → Draws k → Draws k → Draws k
together zero    _        _        = tt
together (suc k) (ds , b) (es , c) = together k ds es , (b or c)

-- No draw in both
no-common : (k : Nat) → Draws k → Draws k → Bool
no-common zero    _            _            = true
no-common (suc k) (ds , true)  (es , true)  = false
no-common (suc k) (ds , true)  (es , false) = no-common k ds es
no-common (suc k) (ds , false) (es , c)     = no-common k ds es

-- For every variable the draws that its value can have keys of
Known : Ctx → Nat → Set
Known ∅       k = ⊤
Known (Γ ▸ τ) k = Known Γ k × Draws k

one-more : (Γ : Ctx) {k : Nat} → Known Γ k → Known Γ (suc k)
one-more ∅       ks       = tt
one-more (Γ ▸ τ) (ks , d) = one-more Γ ks , (d , false)

-- Those of the variables that are flagged
gathered : (Γ : Ctx) (k : Nat) → Flags Γ → Known Γ k → Draws k
gathered ∅       k fs       ks       = none-of k
gathered (Γ ▸ τ) k (fs , true)  (ks , d) = together k (gathered Γ k fs ks) d
gathered (Γ ▸ τ) k (fs , false) (ks , d) = gathered Γ k fs ks

-- Every argument is a draw of its own, and so is every binding.
longer : Ctx → Nat → Nat
longer ∅       k = k
longer (Φ ▸ σ) k = suc (longer Φ k)

lifted : (Φ : Ctx) {k : Nat} → Draws k → Draws (longer Φ k)
lifted ∅       d = d
lifted (Φ ▸ σ) d = lifted Φ d , false

arguments : ∀ {Γ Φ} (k : Nat) → Args Γ Φ → Known Γ k → Known Φ (longer Φ k)
arguments k ε ks = tt
arguments {Γ} {Φ ▸ σ} k (as ▹ a) ks = one-more Φ (arguments k as ks) , (lifted Φ (gathered Γ k (uses a) ks) , loud a)

split : ∀ {Γ τ} (k : Nat) → Exp Γ τ → Known Γ k → Bool
split {Γ} k (pairᵉ a b) ks = no-common k (gathered Γ k (uses a) ks) (gathered Γ k (uses b) ks)
split {Γ} k (bindᵉ a b) ks = split (suc k) b (one-more Γ ks , (gathered Γ k (uses a) ks , loud a))
split k (call {Δ = Φ} c as) ks = split (longer Φ k) c (arguments k as ks)
split k (var x)     ks = false       -- the rest isn't covered, and is refused
split k zeroᵉ       ks = false
split k (sucᵉ e)    ks = false
split k (a ⁇ᵉ b)    ks = false
split k failᵉ       ks = false
split k (rec e z b) ks = false

------------------------------------------------------------------------
-- What the check says about programs. Every draw has a region, and no two of them share a key.

Regions : Nat → Set
Regions zero    = ⊤
Regions (suc k) = Regions k × Region

Within-any : (k : Nat) → Regions k → ID → Set
Within-any zero    _        i = ⊥
Within-any (suc k) (rs , r) i = Within-any k rs i ⊎ (r ∋ i)

Own : (k : Nat) → Regions k → Set
Own zero    _        = ⊤
Own (suc k) (rs , r) = Own k rs × ((i : ID) → Within-any k rs i → r ∋ i → ⊥)

Of : (k : Nat) → Regions k → Draws k → ID → Set
Of zero    _        _        i = ⊥
Of (suc k) (rs , r) (ds , b) i = Of k rs ds i ⊎ ((b ≡ true) × (r ∋ i))

Holds : (Γ : Ctx) (k : Nat) → Regions k → Known Γ k → Envᴸ Γ → Set
Holds ∅       k rs ks       γ       = ⊤
Holds (Γ ▸ τ) k rs (ks , d) (γ , t) = Holds Γ k rs ks γ × ((i : ID) → Inside τ i t → Of k rs d i)

private
  of-any : (k : Nat) (rs : Regions k) (ds : Draws k) {i : ID} → Of k rs ds i → Within-any k rs i
  of-any (suc k) (rs , r) (ds , b) (inl o)       = inl (of-any k rs ds o)
  of-any (suc k) (rs , r) (ds , b) (inr (_ , o)) = inr o

  of-left : (k : Nat) (rs : Regions k) (ds es : Draws k) {i : ID} → Of k rs ds i → Of k rs (together k ds es) i
  of-left (suc k) (rs , r) (ds , b) (es , c) (inl o)       = inl (of-left k rs ds es o)
  of-left (suc k) (rs , r) (ds , b) (es , c) (inr (e , o)) = inr (or-left b c e , o)

  of-right : (k : Nat) (rs : Regions k) (ds es : Draws k) {i : ID} → Of k rs es i → Of k rs (together k ds es) i
  of-right (suc k) (rs , r) (ds , b) (es , c) (inl o)       = inl (of-right k rs ds es o)
  of-right (suc k) (rs , r) (ds , b) (es , c) (inr (e , o)) = inr (or-right b c e , o)

  -- The heart: two sets without a common draw have no common key.
  apart : (k : Nat) (rs : Regions k) → Own k rs → (ds es : Draws k) → no-common k ds es ≡ true → (i : ID) → Of k rs ds i → Of k rs es i → ⊥
  apart zero rs o ds es e i () y
  apart (suc k) (rs , r) (o , f) (ds , true)  (es , true)  () i x y
  apart (suc k) (rs , r) (o , f) (ds , true)  (es , false) e i (inl x) (inl y) = apart k rs o ds es e i x y
  apart (suc k) (rs , r) (o , f) (ds , true)  (es , false) e i (inr (_ , a)) (inl y) = f i (of-any k rs es y) a
  apart (suc k) (rs , r) (o , f) (ds , b)     (es , false) e i x (inr (() , _))
  apart (suc k) (rs , r) (o , f) (ds , false) (es , c)     e i (inl x) (inl y) = apart k rs o ds es e i x y
  apart (suc k) (rs , r) (o , f) (ds , false) (es , c)     e i (inl x) (inr (_ , a)) = f i (of-any k rs ds x) a
  apart (suc k) (rs , r) (o , f) (ds , false) (es , c)     e i (inr (() , _)) y

  of-gathered : (Γ : Ctx) (k : Nat) (rs : Regions k) (fs : Flags Γ) (ks : Known Γ k) (γ : Envᴸ Γ) {i : ID} → Holds Γ k rs ks γ → Used Γ fs γ i → Of k rs (gathered Γ k fs ks) i
  of-gathered (Γ ▸ τ) k rs (fs , true)  (ks , d) (γ , t) (h , g) (inl u)       = of-left k rs (gathered Γ k fs ks) d (of-gathered Γ k rs fs ks γ h u)
  of-gathered (Γ ▸ τ) k rs (fs , true)  (ks , d) (γ , t) (h , g) (inr (_ , o)) = of-right k rs (gathered Γ k fs ks) d (g _ o)
  of-gathered (Γ ▸ τ) k rs (fs , false) (ks , d) (γ , t) (h , g) (inl u)       = of-gathered Γ k rs fs ks γ h u
  of-gathered (Γ ▸ τ) k rs (fs , false) (ks , d) (γ , t) (h , g) (inr (() , _))

  holds-more : (Γ : Ctx) (k : Nat) (rs : Regions k) (r : Region) (ks : Known Γ k) (γ : Envᴸ Γ) → Holds Γ k rs ks γ → Holds Γ (suc k) (rs , r) (one-more Γ ks) γ
  holds-more ∅       k rs r ks       γ       h       = tt
  holds-more (Γ ▸ τ) k rs r (ks , d) (γ , t) (h , g) = holds-more Γ k rs r ks γ h , λ i o → inl (g i o)

  of-origin : (Γ : Ctx) (k : Nat) (rs : Regions k) (r : Region) (l : Bool) (fs : Flags Γ) (ks : Known Γ k) (γ : Envᴸ Γ) {i : ID}
            → Holds Γ k rs ks γ → Origin l r Γ fs γ i → Of (suc k) (rs , r) (gathered Γ k fs ks , l) i
  of-origin Γ k rs r l fs ks γ h (inl x) = inr x
  of-origin Γ k rs r l fs ks γ h (inr u) = inl (of-gathered Γ k rs fs ks γ h u)

-- The regions of the arguments, and what they hold
record Taken {Γ Φ : Ctx} (k : Nat) (rs : Regions k) (ks : Known Γ k) (as : Args Γ Φ) (δ : Envᴸ Φ) (A : Region) : Set where
  field
    regions : Regions (longer Φ k)
    owned   : Own (longer Φ k) regions
    holds   : Holds Φ (longer Φ k) regions (arguments k as ks) δ
    old     : (d : Draws k) (i : ID) → Of k rs d i → Of (longer Φ k) regions (lifted Φ d) i
    from    : (i : ID) → Within-any (longer Φ k) regions i → Within-any k rs i ⊎ (A ∋ i)
open Taken

Foreign-to : (k : Nat) → Regions k → Region → Set
Foreign-to k rs A = (i : ID) → Within-any k rs i → A ∋ i → ⊥

taken : ∀ {Γ Φ as gs A} → Tr* Γ Φ as gs A → (k : Nat) (rs : Regions k) (ks : Known Γ k) (γ : Envᴸ Γ)
      → Own k rs → Holds Γ k rs ks γ → Foreign-to k rs A → Taken k rs ks as (gs γ) A
taken εᵗ k rs ks γ o h f = record { regions = rs ; owned = o ; holds = tt ; old = λ d i x → x ; from = λ i x → inl x }
taken {Γ} {gs = gs} (_▹ᵗ_ {Φ = Φ} {as = as} {a} {A = A} {B} {apart = q} ts t) k rs ks γ o h f = record
  { regions = regions T , B
  ; owned   = owned T , λ i x b → new i (from T i x) b
  ; holds   = holds-more Φ (longer Φ k) (regions T) B (arguments k as ks) (fst (gs γ)) (holds T) , λ i x → mine i (of-origin Γ k rs B (loud a) (uses a) ks γ h (origin t γ i x))
  ; old     = λ d i x → inl (old T d i x)
  ; from    = λ { i (inl x) → wider i (from T i x) ; i (inr b) → inr (inr b) } }
  where
  T = taken ts k rs ks γ o h (λ i x a → f i x (inl a))
  new : (i : ID) → Within-any k rs i ⊎ (A ∋ i) → B ∋ i → ⊥
  new i (inl x) b = f i x (inr b)
  new i (inr a) b = q i a b
  wider : (i : ID) → Within-any k rs i ⊎ (A ∋ i) → Within-any k rs i ⊎ ((A ∋ i) ⊎ (B ∋ i))
  wider i (inl x) = inl x
  wider i (inr a) = inr (inl a)
  mine : (i : ID) → Of (suc k) (rs , B) (gathered Γ k (uses a) ks , loud a) i → Of (suc (longer Φ k)) (regions T , B) (lifted Φ (gathered Γ k (uses a) ks) , loud a) i
  mine i (inl x) = inl (old T _ i x)
  mine i (inr x) = inr x
taken (in* g ts) k rs ks γ o h f = record { regions = regions T ; owned = owned T ; holds = holds T ; old = old T ; from = λ i x → wider i (from T i x) }
  where
  T = taken ts k rs ks γ o h (λ i x a → f i x (g i a))
  wider : (i : ID) → _ ⊎ _ → _
  wider i (inl x) = inl x
  wider i (inr a) = inr (g i a)

-- A pair whose fields share no key. It stands there: nothing has to be searched to come to it.
Parted : (τ : Ty) → Lifted τ → Set
Parted nat         t = ⊥
Parted (nat ⊗ nat) t = Σ Natᴸ λ a → Σ Natᴸ λ b → (t ≡ pairᴸ a b) × ((i : ID) → insideᴺ i a → insideᴺ i b → ⊥)
Parted (nat ⊗ (_ ⊗ _)) t = ⊥
Parted ((_ ⊗ _) ⊗ _)   t = ⊥

parted : ∀ {Γ τ e f A} → Tr Γ τ e f A → (k : Nat) (rs : Regions k) (ks : Known Γ k) (γ : Envᴸ Γ)
       → Own k rs → Holds Γ k rs ks γ → Foreign-to k rs A → split k e ks ≡ true → Parted τ (f γ)
parted {Γ} (pairᵗ {a = a} {b} {g = g} {h} {A} {B} eq t u q) k rs ks γ o hs f yes = g γ , h γ , eq γ , λ i x y → two i (origin t γ i x) (origin u γ i y)
  where
  in-old : (fs : Flags Γ) {i : ID} → Used Γ fs γ i → Of k rs (gathered Γ k fs ks) i
  in-old fs = of-gathered Γ k rs fs ks γ hs
  two : (i : ID) → Origin (loud a) A Γ (uses a) γ i → Origin (loud b) B Γ (uses b) γ i → ⊥
  two i (inl (_ , x)) (inl (_ , y)) = q i x y
  two i (inl (_ , x)) (inr v)       = f i (of-any k rs _ (in-old (uses b) v)) (inl x)
  two i (inr u)       (inl (_ , y)) = f i (of-any k rs _ (in-old (uses a) u)) (inr y)
  two i (inr u)       (inr v)       = apart k rs o _ _ yes i (in-old (uses a) u) (in-old (uses b) v)
parted {Γ} {τ} (bindᵗ {a = a} {g = g} {h} {A} {B} eq t u q) k rs ks γ o hs f yes = subst (Parted τ) (sym (eq γ))
  (parted u (suc k) (rs , A) (one-more Γ ks , (gathered Γ k (uses a) ks , loud a)) (γ , g γ) (o , λ i x a → f i x (inl a))
    (holds-more Γ k rs A ks γ hs , λ i x → of-origin Γ k rs A (loud a) (uses a) ks γ hs (origin t γ i x))
    (λ { i (inl x) b → f i x (inr b) ; i (inr a) b → q i a b }) yes)
parted {Γ} {τ} (callᵗ {Φ = Φ} {as = as} {gs = gs} {A} {B} eq ts t q) k rs ks γ o hs f yes = subst (Parted τ) (sym (eq γ))
  (parted t (longer Φ k) (regions T) (arguments k as ks) (gs γ) (owned T) (holds T) (λ i x b → away i (from T i x) b) yes)
  where
  T = taken ts k rs ks γ o hs (λ i x a → f i x (inl a))
  away : (i : ID) → Within-any k rs i ⊎ (A ∋ i) → B ∋ i → ⊥
  away i (inl x) b = f i x (inr b)
  away i (inr a) b = q i a b
parted (inᵗ g t) k rs ks γ o hs f yes = parted t k rs ks γ o hs (λ i x a → f i x (g i a)) yes
parted (varᵗ x eq) k rs ks γ o hs f ()
parted (zeroᵗ eq) k rs ks γ o hs f ()
parted (sucᵗ eq t) k rs ks γ o hs f ()
parted (failᵗ eq) k rs ks γ o hs f ()
parted (choiceᵗ i eq t u _ _) k rs ks γ o hs f ()
parted (recᵗ next s eq un t tz tb st _) k rs ks γ o hs f ()

------------------------------------------------------------------------
-- What a client gets: the search tree of the pair is that of two trees, one after the other,
-- the right one is the SAME for every left answer, and no key is in both.

Separate : {A B : Set} → Tree A → Tree B → Set
Separate t u = (i : ID) → i occurs-in t → i occurs-in u → ⊥

paired : {A B : Set} → Tree A → Tree B → Tree (A × B)
paired t u = t >>=ᵀ λ a → u >>=ᵀ λ b → ret (a , b)

record Independent (t : Pairᴸ) : Set where
  constructor independent
  field
    left-part  : Natᴸ
    right-part : Natᴸ
    as-paired  : observePair t ≡ paired (observeNat left-part) (observeNat right-part)
    no-key     : Separate (observeNat left-part) (observeNat right-part)
open Independent public

observed-key : (i : ID) (t : Natᴸ) → i occurs-in observeNat t → insideᴺ i t
observed-key i (sucᴸ t)        o             = observed-key i t (mapped (observeNat t) o)
  where
  mapped : (u : Tree Nat) → i occurs-in (u >>=ᵀ λ x → ret (suc x)) → i occurs-in u
  mapped (choice j l r) (inl e)       = inl e
  mapped (choice j l r) (inr (inl o)) = inr (inl (mapped l o))
  mapped (choice j l r) (inr (inr o)) = inr (inr (mapped r o))
observed-key i (choiceᴺ j l r) (inl e)       = inl e
observed-key i (choiceᴺ j l r) (inr (inl o)) = inr (inl (observed-key i l o))
observed-key i (choiceᴺ j l r) (inr (inr o)) = inr (inr (observed-key i r o))

certificate : ∀ {Γ e f A} → Tr Γ (nat ⊗ nat) e f A → (k : Nat) (rs : Regions k) (ks : Known Γ k) (γ : Envᴸ Γ)
            → Own k rs → Holds Γ k rs ks γ → Foreign-to k rs A → split k e ks ≡ true → Independent (f γ)
certificate t k rs ks γ o hs f yes = from-parts (parted t k rs ks γ o hs f yes)
  where
  from-parts : {t : Pairᴸ} → Parted (nat ⊗ nat) t → Independent t
  from-parts (a , b , refl , no) = independent a b refl λ i x y → no i (observed-key i a x) (observed-key i b y)
