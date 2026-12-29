{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33L, when places are given back. If each session that has a version still wishes to
-- give up a part of it, and the part common to all has places, it goes (`given-back-when`). So
-- it goes at the release of the last session that kept the version (`last-one-goes`). A session
-- that looks up has no wish any more (`used-again`). If nobody else has the version, a clear
-- leaves the same pool as CA32L's (`as-thrifty`).
module CA33L.Reclaim where

open import Kics.Base
open import Agda.Builtin.Nat using (_==_ ; _<_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA13D.Arithmetic using (test-true ; never)
open import CA14C.Program using (map)
open import CA28Q.Bounded using (Bounded ; evict)
open import CA29I.Fresh using (All)
open import CA29I.Pool using (among)
open import CA30K.Pool using (Question ; live ; taken ; Tagged ; tagged ; is ; Command ; lookup ; release ; clear)
open import CA30K.Charge using (==-self ; ==-reads)
open import CA31L.Kept using (Sound ; sound ; told-sound ; module Longer)
open import CA32L.Kept using (only-those-named)
open import CA32L.Thrift using (Clearing ; left ; frees ; clearing ; clearing-if ; keepers ; keeps ; keeps-if ; given-back ; act ; together)
open import CA33L.Wishes
open import CA33L.Bound
open import CA33L.Kept

private variable
  A : Set

-- This part of the member's index has places.
Has-places : List Bool → Member A → Set
Has-places ds (member (tagged (live _ _ S) _) _) = suc (Bounded.used (evict ds S)) ≤ Bounded.used S

private
  made : (k u u′ : Nat) → k ≡ 0 → suc u′ ≤ u → clearing k u u′ ≡ frees
  made zero    u u′ _ l = cong clearing-if (test-true (suc u′) u l)
  made (suc _) u u′ () l

  nothing-of : {X : Set} → ⊥ → X
  nothing-of ()

------------------------------------------------------------------------
-- 1. If all wish it

module _ {A : Set} (s b x i : Nat) (ws : List Wish) (j : Nat) (all : List (Member A)) where

  given-back-when : Sound s b (commons s b x i all) → Bound ws all → (M : Member A) → holder j all ≡ just M → (ds : List Bool) → agreed j ws ≡ just ds
                  → All (λ U → entry-of U ≡ just j → Wished (called U) j ds ws) all → Has-places ds M → Given-back ws j (commons s b x i all) (settle ws j (commons s b x i all))
  given-back-when Z B M@(member (tagged (live _ q S) _) f) h ds a wished places = by (Settled.outcome (settle-sound s b x i ws j all Z B))
    where
    P = commons s b x i all
    is-freed : settle ws j P ≡ settled-as ws j frees q (evict ds S) f P
    is-freed = trans (cong (λ r → settled-for ws j r P) h) (trans (cong (λ r → settled-by ws j r M P) a)
      (cong (λ c → settled-as ws j c q (evict ds S) f P) (made (keepers (askers j ws) j all) (Bounded.used S) (Bounded.used (evict ds S))
        (none-keeps (askers j ws) j all (all-map (λ U w e → wished-asker (called U) j ds ws (w e)) all wished)) places)))
    by : (settle ws j P ≡ wishing ws P) ⊎ Given-back ws j P (settle ws j P) → Given-back ws j P (settle ws j P)
    by (inr G) = G
    by (inl e) = nothing-of (never i (subst (_≤ i) (trans (cong (λ W → Commons.fresh-id (Wishing.pool W)) (sym e)) (cong (λ W → Commons.fresh-id (Wishing.pool W)) is-freed)) (≤-refl i)))

-- The session that is released kept the version, and all others that have it still wish to give
-- up a part. The common part goes with the release, and the charge is less than what the
-- others were charged. Whoever has another version keeps it (`Given-back.spared`).
last-one-goes : (s b x i n j : Nat) (ws : List Wish) (all Ms : List (Member A)) (K M : Member A) (ds : List Bool)
              → Fine-state s b (wishing ws (commons s b x i all)) → taken called n all ≡ just (K , Ms) → entry-of K ≡ just j
              → holder j Ms ≡ just M → agreed j (without n ws) ≡ just ds → All (λ U → entry-of U ≡ just j → Wished (called U) j ds (without n ws)) Ms → Has-places ds M
              → Given-back (without n ws) j (commons s b x i Ms) (snd (step (release n) (wishing ws (commons s b x i all))))
last-one-goes s b x i n j ws all Ms K M ds (fine-state Z B) t k h a w p =
  subst (λ r → Given-back (without n ws) j (commons s b x i Ms) (snd (on-leave ws s b x i n all r))) (sym t)
    (subst (λ e → Given-back (without n ws) j (commons s b x i Ms) (settle-at (without n ws) e (commons s b x i Ms))) (sym k)
      (given-back-when s b x i (without n ws) j Ms (subst (λ r → Sound s b (snd (on-release s b x i all r))) t (fst (told-sound s b (release n) (commons s b x i all) Z))) rest M h ds a w p))
  where
  rest : Bound (without n ws) Ms
  rest = rest-bound n ws K Ms (subst (Is-named n) t (found-named n all)) (subst (Bound-found ws) t (found-bound n ws all B))

------------------------------------------------------------------------
-- 2. A wish ends with the next use.

used-again : (n k : Nat) (W : Wishing A) (K : Member A) (Ms : List (Member A)) → taken called n (Commons.members (Wishing.pool W)) ≡ just (K , Ms)
           → All (λ w → (n == Wish.who w) ≡ false) (Wishing.wishes (snd (step (lookup n k) W)))
used-again {A} n k (wishing ws P@(commons s b x i all)) K Ms t =
  subst (λ r → All (λ w → (n == Wish.who w) ≡ false) (Wishing.wishes (snd (after-lookup ws i n r (on-lookup s b x i k all r))))) (sym t) (by (i < Commons.fresh-id (snd (looked-up s b x i k (K , Ms)))) (entry-of K))
  where
  none : All (λ w → (n == Wish.who w) ≡ false) (without n ws)
  none = all-map (λ w → snd) (without n ws) (unless-all {P = λ _ → ⊤} (λ w → n == Wish.who w) ws (each ws))
    where
    each : (vs : List Wish) → All (λ _ → ⊤) vs
    each []       = tt
    each (v ∷ vs) = tt , each vs
  by : (c : Bool) (e : Maybe Nat) → All (λ w → (n == Wish.who w) ≡ false) (replaced-if c e (without n ws))
  by false _        = none
  by true  nothing  = none
  by true  (just j) = unless-still (λ w → j == Wish.version w) (without n ws) none

------------------------------------------------------------------------
-- 3. Without siblings, CA32L's clear

private
  whole-too : (bs : List Bool) → common bs [] ≡ just bs
  whole-too []       = refl
  whole-too (b ∷ bs) = refl

  -- No wish is about a version that nobody has.
  nobody-asks : (j : Nat) (ws : List Wish) → All (λ w → (j == Wish.version w) ≡ false) ws → agreed j ws ≡ just []
  nobody-asks j []                 h        = refl
  nobody-asks j (wish n i bs ∷ ws) (h , hs) = trans (cong (λ c → agreed-if c bs (agreed j ws)) h) (nobody-asks j ws hs)

  not-held : (m j : Nat) (Us : List (Member A)) → keepers [] j Us ≡ 0 → Holds m j Us → ⊥
  not-held m j Us z = go Us (only-those-named [] j Us z)
    where
    go : (Vs : List (Member _)) → All (λ U → entry-of U ≡ just j → false ≡ true) Vs → Holds m j Vs → ⊥
    go (V ∷ Vs) (g , _)  (inl (_ , e)) with g e
    ... | ()
    go (V ∷ Vs) (_ , gs) (inr h)       = go Vs gs h

module _ {A : Set} (s b x i n : Nat) (bs : List Bool) (ws : List Wish) (all : List (Member A)) where

  private
    P : Commons A
    P = commons s b x i all

  as-thrifty : Bound ws all → (m : Nat) (q : Question A) (S : Bounded A (Question.width q)) (j f : Nat) (Ms : List (Member A))
             → taken called n all ≡ just (member (tagged (live m q S) (just j)) f , Ms) → keepers [] j Ms ≡ 0
             → Wishing.pool (snd (step (clear n bs) (wishing ws P))) ≡ snd (act (together n [] bs) P)
  as-thrifty B m q S j f Ms t z =
    trans (cong (λ r → Wishing.pool (snd (on-wish ws s b x i bs all r))) t)
      (trans (trans (cong (λ r → Wishing.pool (settled-for vs j r P′)) (cong (λ c → holder-if c K (holder j Ms)) (==-self j)))
        (trans (cong (λ r → Wishing.pool (settled-by vs j r K P′)) (trans (cong (λ c → agreed-if c bs (agreed j (without m ws))) (==-self j)) (trans (cong (with-part bs) (nobody-asks j (without m ws) others-elsewhere)) (whole-too bs))))
          (trans (cong (λ k → Wishing.pool (settled-as vs j (clearing k (Bounded.used S) (Bounded.used S′)) q S′ f P′)) no-keeper) (same (clearing 0 (Bounded.used S) (Bounded.used S′))))))
        (trans (cong (λ k → snd (given-back s b x i (clearing k (Bounded.used S) (Bounded.used S′)) m q S S′ f j Ms)) (sym z))
          (sym (cong (λ r → snd (CA32L.Thrift.on-together s b x i [] bs all r)) t))))
    where
    K : Member A
    K = member (tagged (live m q S) (just j)) f
    vs = wish m j bs ∷ without m ws
    P′ = commons s b x i (K ∷ Ms)
    S′ = evict bs S
    in-Ms : Bound (without m ws) Ms
    in-Ms = rest-bound m ws K Ms (==-self m) (subst (Bound-found ws) t (found-bound n ws all B))
    others-elsewhere : All (λ w → (j == Wish.version w) ≡ false) (without m ws)
    others-elsewhere = all-map (λ w h → by w (j == Wish.version w) refl h) (without m ws) (Bound.held in-Ms)
      where
      by : (w : Wish) (c : Bool) → (j == Wish.version w) ≡ c → Of Ms w → c ≡ false
      by w false _ _ = refl
      by w true  d h = nothing-of (not-held (Wish.who w) j Ms z (subst (λ k → Holds (Wish.who w) k Ms) (sym (==-reads j (Wish.version w) d)) h))
    own-wish : among m (askers j vs) ≡ true
    own-wish = wished-asker m j bs vs (inl (refl , refl , ([] , sym (end bs))))
      where
      end : (xs : List Bool) → (xs ++ []) ≡ xs
      end []       = refl
      end (x ∷ xs) = cong (x ∷_) (end xs)
    no-keeper : keepers (askers j vs) j (K ∷ Ms) ≡ 0
    no-keeper = none-keeps (askers j vs) j (K ∷ Ms) ((λ _ → own-wish) , all-map (λ U g e → different (g e)) Ms (only-those-named [] j Ms z))
      where
      different : {X : Set} → false ≡ true → X
      different ()
    same : (c : Clearing) → Wishing.pool (settled-as vs j c q S′ f P′) ≡ snd (given-back s b x i c m q S S′ f j Ms)
    same left  = refl
    same frees = cong (commons s b x (suc i)) (Longer.as-given s b x i m q S (just j) f Ms S′)
