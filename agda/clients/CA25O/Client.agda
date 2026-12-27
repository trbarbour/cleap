{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25O, CA23R's client with the delay. The parts are CA23R's: one success by the ordinary
-- search, one from the record, and the permission. New is only which success gets which.
module CA25O.Client where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime
open import CA13A.Agreement using (encode ; encoded ; decoded)
open import CA13A.Stream using (Stream ; done ; decode)
open import CA13I.Keys using (keys ; Agree)
open import CA13I.Replay using (Trace ; trace ; made ; traced ; on-answers)
open import CA20L.Priced using (Worker ; walk ; walkC ; traces ; walk-traced ; Priced ; gather ; select ; select-right)
open import CA20L.Product using (Separate ; pair)
open import CA22J.Continue using (Client ; with-way ; searching)
open import CA22J.Flow using (placed)
open import CA22K.Condition using (Each ; Harmless ; trimmed ; trimmed-walk ; settled-harmless ; trimmed-harmless ; separate-settled)
open import CA22K.Tests using (settled ; settled-sound ; clear ; clear-sound ; distinct ; distinct-all)
open import CA23R.Routes using (Check ; no-check ; one-check ; each-time ; over ; flat ; over-search ; over-traces ; tracing ; its-state ; tracing-gives ; from-caller ; going-on ; going-on-gives)
open import CA23R.Serve
open import CA23R.Streams
open import CA25O.Delay

private variable
  A B C : Set

------------------------------------------------------------------------
-- The client

module Delayed {A B C : Set} (go : Going A B C) where
  open Engine go using (afresh ; listed ; either) public

  delaying : Patience → (Decisions → Bool) → Nat → Decisions → Tree A → Tree B → Tree B → Stream C
  delaying w allow n δ t u v = shareᴸ (gather with-way n 0 [] δ v) λ r →
    waiting w (afresh δ u) (λ x → either (allow (made x)) δ u r x) (successes n [] δ t exhausted done) exhausted

  -- The same with a note of each question and each use of the record
  noted : Patience → (Decisions → Bool) → Nat → Decisions → Tree A → Tree B → Tree B → Stream (Event C)
  noted w allow n δ t u v = shareᴸ (gather with-way n 0 [] δ v) λ r →
    waiting w (silent (afresh δ u)) (noting (λ x → allow (made x)) (listed δ r) (afresh δ u)) (successes n [] δ t exhausted done) exhausted

  -- And CA23R's own client with the notes, for comparison
  noted-first : (Decisions → Bool) → Nat → Decisions → Tree A → Tree B → Tree B → Stream (Event C)
  noted-first allow n δ t u v = shareᴸ (gather with-way n 0 [] δ v) λ r →
    but-first (silent (afresh δ u)) (noting (λ x → allow (made x)) (listed δ r) (afresh δ u)) (successes n [] δ t exhausted done) exhausted

  -- For trees without a common key, and for any trees. These are CA23R's routes.
  apart : Patience → Nat → Decisions → Tree A → Tree B → Stream C
  apart w n δ t u = delaying w (λ _ → true) n δ t u u

  unknown : Patience → Check → Nat → Decisions → Tree A → Tree B → Stream C
  unknown w no-check  n δ t u = delaying w (λ _ → false) n δ t u u
  unknown w one-check n δ t u = shareᴸ (trimmed n δ u) λ v → shareᴸ (settled δ (trimmed n δ t) v) λ c → delaying w (λ _ → c) n δ t u v
  unknown w each-time n δ t u = shareᴸ (trimmed n δ u) λ v → shareᴸ (distinct v) λ ks → delaying w (λ own → clear own ks) n δ t u v

-- Before the first answer no permission is asked for and no record is used, for any client,
-- trees, fuel and decisions.
nothing-before : (go : Going A B C) (allow : Decisions → Bool) (n : Nat) (δ : Decisions) (t : Tree A) (u v : Tree B) → Quiet (Delayed.noted go always allow n δ t u v)
nothing-before go allow n δ t u v = always-quiet (afresh δ u) (noting (λ x → allow (made x)) (listed δ (gather with-way n 0 [] δ v)) (afresh δ u)) (successes n [] δ t exhausted done) exhausted
  where open Delayed go

------------------------------------------------------------------------
-- It is right wherever CA23R's engine is.

module _ {A B C : Set} (go : Going A B C) (W : Client A B C) (gives : Gives go W) where
  open Delayed go
  open Engine go using (Kept ; Stands)

  private
    ++-[] : {X : Set} (xs : List X) → xs ++ [] ≡ xs
    ++-[] []       = refl
    ++-[] (x ∷ xs) = cong (x ∷_) (++-[] xs)

    lower : (n m : Nat) → suc n ≤ m → n ≤ m
    lower zero    m       p = tt
    lower (suc n) (suc m) p = lower n m p

    -- What a second tree gives below one first success
    R : Decisions → Tree B → Trace A → Outcome C
    R δ u (trace a own m) = walk (λ l o b → W l (o ++ (own ++ δ)) a b) m [] (own ++ δ) u

    afresh-means : (δ : Decisions) (u : Tree B) (x : Trace A) → Means (afresh δ u x) (R δ u x)
    afresh-means δ u (trace a own m) = through-means (own ++ δ) (λ l ε b → go l ε a b) (λ l o b → W l (o ++ (own ++ δ)) a b) (λ l o b → gives l (o ++ (own ++ δ)) a b) m [] u

    listed-means : (n : Nat) (δ : Decisions) (u v : Tree B) (x : Trace A) → Stands W gives n δ u v → Trace.spare x ≤ n → Agree (keys v) δ (made x ++ δ)
                 → Means (listed δ (gather with-way n 0 [] δ v) x) (R δ u x)
    listed-means n δ u v (trace a own m) stands p kept q next = trans (along-means _ K (λ y → gives (Trace.spare y) (Trace.made y ++ ε) a (Trace.value y)) (answers o) (status o) q next) (cong (λ o → placed o q next) is)
      where
      ε = own ++ δ
      o = select (λ l x → trace (snd x) (fst x) l) m (gather with-way n 0 [] δ v)
      K : Trace B → Outcome C
      K y = W (Trace.spare y) (Trace.made y ++ ε) a (Trace.value y)
      found : o ≡ walk traces m [] ε v
      found = select-right with-way (λ l x → trace (snd x) (fst x) l) traces [] (λ l o b → cong (λ d → outcome (trace b d l ∷ []) exhausted) (++-[] o)) v m n δ ε p kept
      is : goes K (answers o) (status o) ≡ R δ u (trace a own m)
      is = trans (cong (λ o → goes K (answers o) (status o)) found) (trans (goes-walk K m [] ε v) (stands _ m [] ε p kept))

    within  : (n : Nat) (own ε : Decisions) (t : Tree A) (n₀ : Nat) → n ≤ n₀ → All (λ x → Trace.spare x ≤ n₀) (answers (walk traces n own ε t))
    withinC : (d : Maybe Bool) (n : Nat) (own ε : Decisions) (i : ID) (l r : Tree A) (n₀ : Nat) → n ≤ n₀ → All (λ x → Trace.spare x ≤ n₀) (answers (walkC traces d n own ε i l r))
    within n own ε (ret a)        n₀ p = p , tt
    within n own ε (choice i l r) n₀ p = withinC (decided i ε) n own ε i l r n₀ p
    within n own ε fail           n₀ p = tt
    withinC (just false) n       own ε i l r n₀ p = within n own ε l n₀ p
    withinC (just true)  n       own ε i l r n₀ p = within n own ε r n₀ p
    withinC nothing      zero    own ε i l r n₀ p = tt
    withinC nothing      (suc n) own ε i l r n₀ p = all-both (answers (walk traces n _ _ l)) (within n _ _ l n₀ (lower n n₀ p)) (within n _ _ r n₀ (lower n n₀ p))
      where
      all-both : (xs : List (Trace A)) {ys : List (Trace A)} → All (λ x → Trace.spare x ≤ n₀) xs → All (λ x → Trace.spare x ≤ n₀) ys → All (λ x → Trace.spare x ≤ n₀) (xs ++ ys)
      all-both []       a       b = b
      all-both (x ∷ xs) (e , a) b = e , all-both xs a b

    each-kept : (allow : Decisions → Bool) (δ : Decisions) (v : Tree B) → ((own : Decisions) → allow own ≡ true → Agree (keys v) δ (own ++ δ)) → (xs : List (Trace A)) → All (Kept W gives allow δ v) xs
    each-kept allow δ v f []       = tt
    each-kept allow δ v f (x ∷ xs) = f (made x) , each-kept allow δ v f xs

    never : {X : Set} → false ≡ true → X
    never ()

  module _ (w : Patience) (allow : Decisions → Bool) (n : Nat) (δ : Decisions) (t : Tree A) (u v : Tree B)
    (stands : Stands W gives n δ u v) (kept : All (Kept W gives allow δ v) (answers (walk traces n [] δ t))) where

    private
      O = walk traces n [] δ t
      r = gather with-way n 0 [] δ v

      others : Way (Trace A) C
      others x = either (allow (made x)) δ u r x

      one-means : (x : Trace A) → Trace.spare x ≤ n → Kept W gives allow δ v x → Means (others x) (R δ u x)
      one-means x p e = by (allow (made x)) refl
        where
        by : (c : Bool) → allow (made x) ≡ c → Means (either c δ u r x) (R δ u x)
        by true  a = listed-means n δ u v x stands p (e a)
        by false a = afresh-means δ u x

      all-mean : (xs : List (Trace A)) → All (λ x → Trace.spare x ≤ n) xs → All (Kept W gives allow δ v) xs → All (λ x → Means (others x) (R δ u x)) xs
      all-mean []       a       b       = tt
      all-mean (x ∷ xs) (p , a) (e , b) = one-means x p e , all-mean xs a b

      meant = all-mean (answers O) (within n [] δ t n (≤-refl n)) kept

      known-stream : successes n [] δ t exhausted done ≡ encode (answers O) (status O)
      known-stream = trans (successes-mean n [] δ t exhausted done) (placed-alone O)

      -- All successes in turn are the whole. CA23R has proved it for a client that never asks.
      in-turn-whole : placed (goes (R δ u) (answers O) (status O)) exhausted done ≡ flat (whole W n δ t u)
      in-turn-whole = trans (sym (trans (cong (λ s → but-first (afresh δ u) (λ x → afresh δ u x) s exhausted) known-stream)
          (but-first-means (afresh δ u) (λ x → afresh δ u x) (R δ u) (answers O) (status O) (afresh-means δ u) (all-afresh (answers O)) exhausted)))
        (Engine.serving-right go W gives (λ _ → false) n δ t u u (λ h m own ε p a → refl) (each-kept (λ _ → false) δ u (λ _ → never) (answers O)))
        where
        all-afresh : (xs : List (Trace A)) → All (λ x → Means (afresh δ u x) (R δ u x)) xs
        all-afresh []       = tt
        all-afresh (x ∷ xs) = afresh-means δ u x , all-afresh xs

    delaying-right : delaying w allow n δ t u v ≡ flat (whole W n δ t u)
    delaying-right = trans (cong (λ s → waiting w (afresh δ u) others s exhausted) known-stream)
      (trans (waiting-means w (afresh δ u) others (R δ u) (afresh-means δ u) (answers O) (status O) meant exhausted) in-turn-whole)

    -- The notes are notes of this client.
    noted-same : seen (noted w allow n δ t u v) ≡ delaying w allow n δ t u v
    noted-same = trans (cong (λ s → seen (waiting w (silent (afresh δ u)) (noting (λ x → allow (made x)) (listed δ r) (afresh δ u)) s exhausted)) known-stream)
      (trans (notes-change-nothing (λ x → allow (made x)) (afresh δ u) (listed δ r) (afresh δ u) (R δ u) w (answers O) (status O) (each-chosen (answers O) meant) exhausted)
      (trans (waiting-means w (afresh δ u) _ (R δ u) (afresh-means δ u) (answers O) (status O) (each-chosen (answers O) meant) exhausted)
      (sym (trans (cong (λ s → waiting w (afresh δ u) others s exhausted) known-stream) (waiting-means w (afresh δ u) others (R δ u) (afresh-means δ u) (answers O) (status O) meant exhausted)))))
      where
      each-chosen : (xs : List (Trace A)) → All (λ x → Means (others x) (R δ u x)) xs → All (λ x → Means (by-verdict (allow (made x)) (listed δ r) (afresh δ u) x) (R δ u x)) xs
      each-chosen []       a       = tt
      each-chosen (x ∷ xs) (m , a) = by (allow (made x)) m , each-chosen xs a
        where
        by : (c : Bool) → Means (either c δ u r x) (R δ u x) → Means (by-verdict c (listed δ r) (afresh δ u) x) (R δ u x)
        by true  m = m
        by false m = m

  private
    harmless-kept : (n : Nat) (δ : Decisions) (t : Tree A) (v : Tree B) (allow : Decisions → Bool) → Harmless n δ t v → All (Kept W gives allow δ v) (answers (walk traces n [] δ t))
    harmless-kept n δ t v allow h = go′ (walk traces n [] δ t) (walk-traced n δ t)
      where
      all : (xs : List (Trace A)) → Each (λ x → Agree (keys v) δ (made x ++ δ)) xs → All (Kept W gives allow δ v) xs
      all []       e       = tt
      all (x ∷ xs) (e , a) = (λ _ → e) , all xs a
      go′ : (o : Outcome (Trace A)) → o ≡ traced n δ t → All (Kept W gives allow δ v) (answers o)
      go′ o refl = all (answers o) h

    itself : (n : Nat) (δ : Decisions) (u : Tree B) → Stands W gives n δ u u
    itself n δ u h m own ε p a = refl

    reached : (n : Nat) (δ : Decisions) (u : Tree B) → Stands W gives n δ u (trimmed n δ u)
    reached n δ u h m own ε p a = trimmed-walk h u n m own δ ε p a

  apart-right : (w : Patience) (t : Tree A) (u : Tree B) → Separate t u → (n : Nat) (δ : Decisions) → apart w n δ t u ≡ flat (over W n δ (pair t u))
  apart-right w t u s n δ = delaying-right w (λ _ → true) n δ t u u (itself n δ u) (harmless-kept n δ t u _ (settled-harmless δ n t u (separate-settled δ t u s)))

  unknown-right : (w : Patience) (c : Check) (t : Tree A) (u : Tree B) (n : Nat) (δ : Decisions) → unknown w c n δ t u ≡ flat (over W n δ (pair t u))
  unknown-right w no-check  t u n δ = delaying-right w (λ _ → false) n δ t u u (itself n δ u) (each-kept _ δ u (λ _ → never) (answers (walk traces n [] δ t)))
  unknown-right w one-check t u n δ = by (settled δ (trimmed n δ t) v) refl
    where
    v = trimmed n δ u
    by : (c : Bool) → settled δ (trimmed n δ t) v ≡ c → delaying w (λ _ → c) n δ t u v ≡ flat (over W n δ (pair t u))
    by true  e = delaying-right w (λ _ → true) n δ t u v (reached n δ u) (harmless-kept n δ t v _
      (trimmed-harmless n δ t v (settled-harmless δ n (trimmed n δ t) v (settled-sound δ (trimmed n δ t) v e))))
    by false e = delaying-right w (λ _ → false) n δ t u v (reached n δ u) (each-kept _ δ v (λ _ → never) (answers (walk traces n [] δ t)))
  unknown-right w each-time t u n δ = delaying-right w (λ own → clear own (distinct v)) n δ t u v (reached n δ u)
    (each-kept _ δ v (λ own → clear-sound δ own v (distinct v) (distinct-all v)) (answers (walk traces n [] δ t)))
    where v = trimmed n δ u

------------------------------------------------------------------------
-- For a search that goes on from every pair: the stream is the search of the whole program, with
-- its answers, their order, and its status at the end. And the state at every pair is the search's.

module _ (w : Patience) (n : Nat) (δ : Decisions) (t : Tree A) (u : Tree B) where

  unknown-search : (c : Check) (more : A × B → Tree C) → Delayed.unknown (going-on more) w c n δ t u ≡ flat (search n δ (pair t u >>=ᵀ more))
  unknown-search c more = trans (unknown-right (going-on more) (searching more) (going-on-gives more) w c t u n δ) (cong flat (over-search more n δ (pair t u)))

  apart-search : (more : A × B → Tree C) → Separate t u → Delayed.apart (going-on more) w n δ t u ≡ flat (search n δ (pair t u >>=ᵀ more))
  apart-search more s = trans (apart-right (going-on more) (searching more) (going-on-gives more) w t u s n δ) (cong flat (over-search more n δ (pair t u)))

  unknown-states : (c : Check) → Delayed.unknown tracing w c n δ t u ≡ flat (on-answers (from-caller δ) (traced n δ (pair t u)))
  unknown-states c = trans (unknown-right tracing its-state tracing-gives w c t u n δ) (cong flat (over-traces n δ (pair t u)))

  unknown-decoded : (c : Check) (more : A × B → Tree C) → decode (Delayed.unknown (going-on more) w c n δ t u) ≡ search n δ (pair t u >>=ᵀ more)
  unknown-decoded c more = trans (cong decode (unknown-search c more)) (encoded (answers o) (status o))
    where o = search n δ (pair t u >>=ᵀ more)
