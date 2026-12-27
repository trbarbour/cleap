{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30K, what an identity means. An entry is never changed: if an identity that was given
-- before a history is found in a pool after it, then it was there before, with the same
-- request and the same places (`never-changed`). So an identity that nobody refers to any more
-- is never found again (`never-again`), and no work of one session changes what another one has.
module CA30K.Identity where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_ ; _==_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl ; ≤-suc)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (_≤ᵇ_ ; never)
open import CA14C.Program using (map)
open import CA14C.Project using () renaming (size to length)
open import CA28Q.Bounded using (Bounded ; evict ; request)
open import CA29I.Fresh using (All ; All-found ; taken-all)
open import CA30K.Pool
open import CA30K.Charge using (Content ; content ; was ; just-reads ; ==-self)

private variable
  A : Set

-- Some session refers to this identity, and this is what it has.
Refers : Nat → Content A → List (Tagged A) → Set
Refers i C []       = ⊥
Refers i C (T ∷ Ts) = ((Tagged.entry T ≡ just i) × (content T ≡ C)) ⊎ Refers i C Ts

-- Identities below `x` are known from these sessions.
Known : Nat → List (Tagged A) → Tagged A → Set
Known x Ts T = (i : Nat) → Tagged.entry T ≡ just i → suc i ≤ x → Refers i (content T) Ts

known : (x : Nat) (Ts : List (Tagged A)) → All (Known x Ts) Ts
known x []       = tt
known x (T ∷ Ts) = (λ i e _ → inl (e , refl)) , more-of Ts (known x Ts)
  where
  more-of : (Us : List (Tagged _)) → All (Known x Ts) Us → All (Known x (T ∷ Ts)) Us
  more-of []       h        = tt
  more-of (U ∷ Us) (h , hs) = (λ i e l → inr (h i e l)) , more-of Us hs

emptied-known : (x : Nat) (all : List (Tagged A)) (ns : List Nat) (T : Tagged A) → Known x all T → Known x all (emptied ns T)
emptied-known x all ns T h i e l = subst (λ C → Refers i C all) (sym (fst (snd (was ns T i e)))) (h i (fst (was ns T i e)) l)

-- A new identity isn't below the next one.
new-known : (x : Nat) (all : List (Tagged A)) (S : Live A) → Known x all (tagged S (just x))
new-known x all S i e l with never i (subst (suc i ≤_) (just-reads e) l)
... | ()

KnownPool : Nat → List (Tagged A) → Pool A → Set
KnownPool x all P = All (Known x all) (Pool.sessions P) × (x ≤ Pool.fresh-id P)

module _ {A : Set} (p : Policy) where

  private
    Pair : Set
    Pair = Tagged A × List (Tagged A)

    roomy-known : (b x n : Nat) (all : List (Tagged A)) (T : Tagged A) (Ts : List (Tagged A)) → Known x all T → All (Known x all) Ts
                → Known x all (fst (roomy p b x n T Ts)) × All (Known x all) (snd (roomy p b x n T Ts))
    roomy-known b x n all T Ts h hs = by ((n + charge (T ∷ Ts)) ≤ᵇ b)
      where
      ns = p b n (told-to x T Ts)
      each : (Us : List (Tagged A)) → All (Known x all) Us → All (Known x all) (map (emptied ns) Us)
      each []       g        = tt
      each (U ∷ Us) (g , gs) = emptied-known x all ns U g , each Us gs
      by : (c : Bool) → Known x all (fst (roomy-if c p b x n T Ts)) × All (Known x all) (snd (roomy-if c p b x n T Ts))
      by true  = h , hs
      by false = emptied-known x all ns T h , each Ts hs

    as-known : (s b y x k : Nat) (all : List (Tagged A)) (c : Keeping) (r : Pair) → Known x all (fst r) × All (Known x all) (snd r) → KnownPool x all (snd (looked-up-as p s b y x k c r))
    as-known s b y x k all stays (tagged (live _ _ _) _ , Ts) (h , hs) = (h , hs) , ≤-refl x
    as-known s b y x k all grows (tagged (live n q S) _ , Ts) (h , hs) = (new-known x all (live n q (snd (request (limited (Bounded.used S + wants S k) S) k))) , hs) , ≤-suc x x (≤-refl x)

    looked-up-known : (s b y x k : Nat) (all : List (Tagged A)) (r : Pair) → Known x all (fst r) × All (Known x all) (snd r) → KnownPool x all (snd (looked-up p s b y x k r))
    looked-up-known s b y x k all (T , Ts) = as-known s b y x k all (keeping (wants (Live.held (Tagged.on T)) k) (charge-of T) (b - charge Ts)) (T , Ts)

    cleared-known : (s b y x : Nat) (bs : List Bool) (all : List (Tagged A)) (r : Pair) → Known x all (fst r) × All (Known x all) (snd r) → KnownPool x all (snd (cleared-in p s b y x bs r))
    cleared-known s b y x bs all (tagged (live _ _ _) nothing , Ts)  (h , hs) = (h , hs) , ≤-refl x
    cleared-known s b y x bs all (tagged (live n q S) (just j) , Ts) (h , hs) = by ((Bounded.used (evict bs S) + charge Ts) ≤ᵇ b)
      where
      by : (c : Bool) → KnownPool x all (snd (smaller p s b y x c n q (evict bs S) Ts))
      by true  = (new-known x all (live n q (evict bs S)) , hs) , ≤-suc x x (≤-refl x)
      by false = ((λ _ ()) , hs) , ≤-refl x

  told-known : (c : Command A) (P : Pool A) → KnownPool (Pool.fresh-id P) (Pool.sessions P) (snd (told p c P))
  told-known (open-new q@(question m ws f δ t)) (pool s b y x all) = by (length all < s)
    where
    by : (c : Bool) → KnownPool x all (snd (on-open p s b y x c all q))
    by true  = ((λ _ ()) , known x all) , ≤-refl x
    by false = known x all , ≤-refl x
  told-known (fork n) (pool s b y x all) = by (length all < s) (taken name-of n all) (taken-all (Known x all) name-of n all (known x all))
    where
    by : (c : Bool) (r : Maybe Pair) → All-found (Known x all) r → KnownPool x all (snd (on-fork p s b y x c all r))
    by true  nothing                              h        = known x all , ≤-refl x
    by false nothing                              h        = known x all , ≤-refl x
    by false (just _)                             h        = known x all , ≤-refl x
    by true  (just (tagged (live _ _ _) _ , Ts)) (h , hs) = (h , h , hs) , ≤-refl x
  told-known (lookup n k) (pool s b y x all) = by (taken name-of n all) (taken-all (Known x all) name-of n all (known x all))
    where
    by : (r : Maybe Pair) → All-found (Known x all) r → KnownPool x all (snd (on-lookup p s b y x k all r))
    by nothing         h        = known x all , ≤-refl x
    by (just (T , Ts)) (h , hs) = looked-up-known s b y x k all (roomy p b x (needs T Ts k) T Ts) (roomy-known b x (needs T Ts k) all T Ts h hs)
  told-known (release n) (pool s b y x all) = by (taken name-of n all) (taken-all (Known x all) name-of n all (known x all))
    where
    by : (r : Maybe Pair) → All-found (Known x all) r → KnownPool x all (snd (on-release p s b y x all r))
    by nothing         h        = known x all , ≤-refl x
    by (just (T , Ts)) (h , hs) = hs , ≤-refl x
  told-known (clear n bs) (pool s b y x all) = by (taken name-of n all) (taken-all (Known x all) name-of n all (known x all))
    where
    by : (r : Maybe Pair) → All-found (Known x all) r → KnownPool x all (snd (on-clear p s b y x bs all r))
    by nothing  h = known x all , ≤-refl x
    by (just r) h = cleared-known s b y x bs all r h

  ----------------------------------------------------------------------
  -- Any history

  private
    from : (x : Nat) (all Us : List (Tagged A)) (i : Nat) (C : Content A) → All (Known x all) Us → suc i ≤ x → Refers i C Us → Refers i C all
    from x all (U ∷ Us) i C (h , hs) l (inl (e , g)) = subst (λ C → Refers i C all) g (h i e l)
    from x all (U ∷ Us) i C (h , hs) l (inr g)       = from x all Us i C hs l g

    older : (x y : Nat) (all Us Vs : List (Tagged A)) → x ≤ y → All (Known x all) Us → All (Known y Us) Vs → All (Known x all) Vs
    older x y all Us []       l h g        = tt
    older x y all Us (V ∷ Vs) l h (g , gs) = (λ i e m → from x all Us i (content V) h m (g i e (≤-trans (suc i) x y m l))) , older x y all Us Vs l h gs

  history-known : (x : Nat) (all : List (Tagged A)) (cs : List (Command A)) (P : Pool A) → KnownPool x all P → All (λ r → KnownPool x all (snd r)) (history p cs P)
  history-known x all []       P h       = tt
  history-known x all (c ∷ cs) P (h , l) = now , history-known x all cs P′ now
    where
    P′   = snd (told p c P)
    step = told-known c P
    now  : KnownPool x all P′
    now  = older x (Pool.fresh-id P) all (Pool.sessions P) (Pool.sessions P′) l h (fst step) , ≤-trans x (Pool.fresh-id P) (Pool.fresh-id P′) l (snd step)

  private
    each-of : {E : Set} {P Q : E → Set} → ({x : E} → P x → Q x) → (xs : List E) → All P xs → All Q xs
    each-of f []       h        = tt
    each-of f (x ∷ xs) (h , hs) = f h , each-of f xs hs

  -- What a session has under an identity that was given before the history was there before it.
  never-changed : (P : Pool A) (cs : List (Command A))
                → All (λ r → (i : Nat) (C : Content A) → suc i ≤ Pool.fresh-id P → Refers i C (Pool.sessions (snd r)) → Refers i C (Pool.sessions P)) (history p cs P)
  never-changed P cs = each-of (λ {r} h i C l g → from (Pool.fresh-id P) (Pool.sessions P) (Pool.sessions (snd r)) i C (fst h) l g) (history p cs P)
    (history-known (Pool.fresh-id P) (Pool.sessions P) cs P (known (Pool.fresh-id P) (Pool.sessions P) , ≤-refl (Pool.fresh-id P)))

  private
    found : (i : Nat) (Ts : List (Tagged A)) (C : Content A) → Refers i C Ts → referred i Ts ≡ true
    found i (tagged S e ∷ Ts) C (inl (h , _)) = trans (cong (λ e → is i e || referred i Ts) h) (cong (_|| referred i Ts) (==-self i))
    found i (tagged S e ∷ Ts) C (inr g)       = last (is i e) (found i Ts C g)
      where
      last : (b : Bool) {c : Bool} → c ≡ true → (b || c) ≡ true
      last true  h = refl
      last false h = h

    who : (i : Nat) (Ts : List (Tagged A)) → referred i Ts ≡ true → Σ (Content A) λ C → Refers i C Ts
    who i []                             ()
    who i (tagged S nothing ∷ Ts)       h = fst (who i Ts h) , inr (snd (who i Ts h))
    who i (T@(tagged S (just j)) ∷ Ts) h = by (i == j) refl
      where
      by : (b : Bool) → (i == j) ≡ b → Σ (Content A) λ C → Refers i C (T ∷ Ts)
      by true  e = content T , inl (cong just (sym (CA30K.Charge.==-reads i j e)) , refl)
      by false e = fst on , inr (snd on)
        where on = who i Ts (trans (sym (cong (_|| referred i Ts) e)) h)

  -- An identity that nobody refers to any more is never referred to again.
  never-again : (P : Pool A) (i : Nat) → suc i ≤ Pool.fresh-id P → referred i (Pool.sessions P) ≡ false → (cs : List (Command A)) → All (λ r → referred i (Pool.sessions (snd r)) ≡ false) (history p cs P)
  never-again P i l h cs = each-of (λ {r} g → by (Pool.sessions (snd r)) (g i) (referred i (Pool.sessions (snd r))) refl) (history p cs P) (never-changed P cs)
    where
    by : (Us : List (Tagged A)) → ((C : Content A) → suc i ≤ Pool.fresh-id P → Refers i C Us → Refers i C (Pool.sessions P)) → (b : Bool) → referred i Us ≡ b → referred i Us ≡ false
    by Us g false e = e
    by Us g true  e with trans (sym h) (found i (Pool.sessions P) (fst (who i Us e)) (g (fst (who i Us e)) l (snd (who i Us e))))
    ... | ()
