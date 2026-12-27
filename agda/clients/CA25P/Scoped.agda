{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25P, records in scope for a client that goes on at every pair. Each success of the first
-- tree comes with the record of the second tree that was begun at the last decision before it
-- on a key of that tree. Successes with the same such decisions share it. A record isn't made
-- before a success uses it, and the first success uses none.
module CA25P.Scoped where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime
open import CA13A.Agreement using (encode ; encoded)
open import CA13A.Stream using (Stream ; yield ; done ; decode)
open import CA13I.Keys using (keys ; Agree ; agree-refl ; known)
open import CA13I.Replay using (Trace ; trace ; made ; traced ; on-answers)
open import CA20L.Priced using (Worker ; walk ; walkC ; traces ; Priced ; gather ; select ; select-right)
open import CA20L.Product using (pair)
open import CA22J.Continue using (Client ; with-way ; searching)
open import CA22J.Flow using (Next ; placed)
open import CA22K.Condition using (trimmed)
open import CA22K.Tests using (distinct)
open import CA23R.Routes using (over ; flat ; over-search ; over-traces ; tracing ; its-state ; tracing-gives ; from-caller ; going-on ; going-on-gives)
open import CA23R.Serve
open import CA23R.Streams
open import CA24N.Reach using (kept-part)
open import CA24N.Reuse using (Notes ; noted-down ; note-one ; its-keys ; its-keys-notes)

private variable
  A B C X : Set

------------------------------------------------------------------------
-- The successes with their records

Record : Set → Set
Record B = Priced (Decisions × B)

if-new : Bool → X → X → X
if-new true  x y = x
if-new false x y = y

module Successes {A B : Set} (relevant : ID → Bool) (δ : Decisions) (u : Tree B) where

  record-at : Nat → Decisions → Record B
  record-at n rel = gather with-way n 0 [] (rel ++ δ) u

  -- `own` is the way, `rel` its part on noted keys, `ε` all decisions, `r` the record in scope.
  with-records  : Nat → (own rel ε : Decisions) → Record B → Tree A → Status → Next (Trace A × Record B) → Stream (Trace A × Record B)
  with-recordsC : Maybe Bool → Nat → (own rel ε : Decisions) → Record B → ID → Tree A → Tree A → Status → Next (Trace A × Record B) → Stream (Trace A × Record B)
  below         : Bool → Nat → ID → Bool → (own rel ε : Decisions) → Record B → Tree A → Status → Next (Trace A × Record B) → Stream (Trace A × Record B)
  with-records n own rel ε r (ret a)         p next = yield (trace a own n , r) (next p)
  with-records n own rel ε r (choice i t t′) p next = with-recordsC (decided i ε) n own rel ε r i t t′ p next
  with-records n own rel ε r fail            p next = next p
  with-recordsC (just false) n       own rel ε r i t t′ p next = with-records n own rel ε r t p next
  with-recordsC (just true)  n       own rel ε r i t t′ p next = with-records n own rel ε r t′ p next
  with-recordsC nothing      zero    own rel ε r i t t′ p next = next cut
  with-recordsC nothing      (suc n) own rel ε r i t t′ p next = shareᴸ (relevant i) λ c → below c n i false own rel ε r t p λ q → below c n i true own rel ε r t′ q next
  -- Whether the key is a noted one is asked only when somebody uses the record.
  below c n i b own rel ε r t p next = shareᴸ (noted-down c i b rel) λ rel′ → with-records n ((i , b) ∷ own) rel′ ((i , b) ∷ ε) (if-new c (record-at n rel′) r) t p next

  -- What a record is good for: it was made with enough fuel, from decisions that agree on all
  -- keys of the second tree with those of the success.
  Serves : Nat → Decisions → Record B → Set
  Serves n ε r = Σ Nat λ m → Σ Decisions λ rel → (n ≤ m) × ((r ≡ record-at m rel) × Agree (keys u) (rel ++ δ) ε)

  Good : Trace A × Record B → Set
  Good (trace a own n , r) = Serves n (own ++ δ) r

  firsts : List (Trace A × Record B) → List (Trace A)
  firsts []       = []
  firsts (x ∷ xs) = fst x ∷ firsts xs

  -- The flow gives the successes `o`, in order and with the status, each with a good record.
  Records : (Status → Next (Trace A × Record B) → Stream (Trace A × Record B)) → Outcome (Trace A) → Set
  Records f o = Σ (List (Trace A × Record B)) λ xs → Means f (outcome xs (status o)) × ((firsts xs ≡ answers o) × All Good xs)

  private
    lower : (n m : Nat) → suc n ≤ m → n ≤ m
    lower zero    m       p = tt
    lower (suc n) (suc m) p = lower n m p

    firsts-++ : (xs ys : List (Trace A × Record B)) → firsts (xs ++ ys) ≡ firsts xs ++ firsts ys
    firsts-++ []       ys = refl
    firsts-++ (x ∷ xs) ys = cong (fst x ∷_) (firsts-++ xs ys)

    all-++ : (xs ys : List (Trace A × Record B)) → All Good xs → All Good ys → All Good (xs ++ ys)
    all-++ []       ys a       b = b
    all-++ (x ∷ xs) ys (g , a) b = g , all-++ xs ys a b

    both-lists : {xs xs′ ys ys′ : List (Trace A)} → xs ≡ xs′ → ys ≡ ys′ → xs ++ ys ≡ xs′ ++ ys′
    both-lists refl refl = refl

    -- `n` may be less than the fuel that the record was made with.
    Made : Nat → Decisions → Record B → Set
    Made n rel r = Σ Nat λ m → (n ≤ m) × (r ≡ record-at m rel)

  module _ (all : Notes relevant u) where

    records-right  : (n : Nat) (own rel : Decisions) (r : Record B) (t : Tree A) → Made n rel r → Agree (keys u) (rel ++ δ) (own ++ δ) → Records (with-records n own rel (own ++ δ) r t) (walk traces n own (own ++ δ) t)
    records-rightC : (d : Maybe Bool) (n : Nat) (own rel : Decisions) (r : Record B) (i : ID) (t t′ : Tree A) → Made n rel r → Agree (keys u) (rel ++ δ) (own ++ δ)
                   → Records (with-recordsC d n own rel (own ++ δ) r i t t′) (walkC traces d n own (own ++ δ) i t t′)
    records-right n own rel r (ret a)         (m , p , e) g = ((trace a own n , r) ∷ []) , one-only , refl , ((m , rel , p , e , g) , tt)
      where
      one-only : Means (with-records n own rel (own ++ δ) r (ret a)) (outcome ((trace a own n , r) ∷ []) exhausted)
      one-only exhausted next = refl
      one-only cut       next = refl
    records-right n own rel r (choice i t t′) q g = records-rightC (decided i (own ++ δ)) n own rel r i t t′ q g
    records-right n own rel r fail            q g = [] , (λ { exhausted next → refl ; cut next → refl }) , refl , tt
    records-rightC (just false) n       own rel r i t t′ q g = records-right n own rel r t q g
    records-rightC (just true)  n       own rel r i t t′ q g = records-right n own rel r t′ q g
    records-rightC nothing      zero    own rel r i t t′ q g = [] , (λ { exhausted next → refl ; cut next → refl }) , refl , tt
    records-rightC nothing      (suc n) own rel r i t t′ (m , p , e) g = both-sides (side false t) (side true t′)
      where
      side : (b : Bool) (t : Tree A) → Records (below (relevant i) n i b own rel (own ++ δ) r t) (walk traces n ((i , b) ∷ own) ((i , b) ∷ own ++ δ) t)
      side b t = records-right n ((i , b) ∷ own) (noted-down (relevant i) i b rel) _ t (made-below (relevant i)) (note-one u relevant all i b {rel} {δ} g)
        where
        made-below : (c : Bool) → Made n (noted-down c i b rel) (if-new c (record-at n (noted-down c i b rel)) r)
        made-below true  = n , ≤-refl n , refl
        made-below false = m , lower n m p , e
      L = walk traces n ((i , false) ∷ own) ((i , false) ∷ own ++ δ) t
      N = walk traces n ((i , true) ∷ own) ((i , true) ∷ own ++ δ) t′
      both-sides : Records (below (relevant i) n i false own rel (own ++ δ) r t) L → Records (below (relevant i) n i true own rel (own ++ δ) r t′) N
                 → Records (with-recordsC nothing (suc n) own rel (own ++ δ) r i t t′) (join L N)
      both-sides (xs , m₁ , e₁ , a₁) (ys , m₂ , e₂ , a₂) = xs ++ ys , in-turn (outcome xs (status L)) (outcome ys (status N)) m₁ m₂ , trans (firsts-++ xs ys) (both-lists e₁ e₂) , all-++ xs ys a₁ a₂

------------------------------------------------------------------------
-- The client. CA23R's engine serves one success; here each has a record of its own.

module Joining {A B C : Set} (go : Going A B C) where
  open Engine go using (afresh ; listed)

  -- `v` is the part of the second tree that the fuel can reach.
  joining : (ID → Bool) → Nat → Decisions → Tree A → Tree B → Stream C
  joining relevant n δ t v = but-first (λ x → afresh δ v (fst x)) (λ x → listed δ (snd x) (fst x)) (with-records n [] [] δ (record-at n []) t exhausted done) exhausted
    where open Successes {A} {B} relevant δ v

  in-scope : Nat → Decisions → Tree A → Tree B → Stream C
  in-scope n δ t u = shareᴸ (trimmed n δ u) λ v → shareᴸ (distinct v) λ ks → joining (λ i → known i ks) n δ t v

  -- No record at all: CA23R's client without a permission
  ordinary : Nat → Decisions → Tree A → Tree B → Stream C
  ordinary n δ t u = Engine.serving go (λ _ → false) n δ t u u

module _ {A B C : Set} (go : Going A B C) (W : Client A B C) (gives : Gives go W) where
  open Engine go using (afresh ; listed)
  open Joining go

  private
    ++-[] : (xs : List X) → xs ++ [] ≡ xs
    ++-[] []       = refl
    ++-[] (x ∷ xs) = cong (x ∷_) (++-[] xs)

    -- What a second tree gives below one first success
    R : Decisions → Tree B → Trace A → Outcome C
    R δ u (trace a own m) = walk (λ l o b → W l (o ++ (own ++ δ)) a b) m [] (own ++ δ) u

    afresh-means : (δ : Decisions) (u : Tree B) (x : Trace A) → Means (afresh δ u x) (R δ u x)
    afresh-means δ u (trace a own m) = through-means (own ++ δ) (λ l ε b → go l ε a b) (λ l o b → W l (o ++ (own ++ δ)) a b) (λ l o b → gives l (o ++ (own ++ δ)) a b) m [] u

  -- From a good record: the decisions that a pair goes on with are the record's part before the
  -- whole way of the success, and the fuel is what the success had, less the record's price.
  listed-means : (relevant : ID → Bool) (δ : Decisions) (u : Tree B) (x : Trace A × Record B) → Successes.Good {A} {B} relevant δ u x → Means (listed δ (snd x) (fst x)) (R δ u (fst x))
  listed-means relevant δ u (trace a own m , r) (n , rel , p , made-so , same) q next =
    trans (along-means _ K (λ y → gives (Trace.spare y) (Trace.made y ++ ε) a (Trace.value y)) (answers o) (status o) q next) (cong (λ o → placed o q next) is)
    where
    ε = own ++ δ
    pick : Record B → Outcome (Trace B)
    pick = select (λ l x → trace (snd x) (fst x) l) m
    o = pick r
    K : Trace B → Outcome C
    K y = W (Trace.spare y) (Trace.made y ++ ε) a (Trace.value y)
    found : o ≡ walk traces m [] ε u
    found = trans (cong pick made-so)
      (select-right with-way (λ l x → trace (snd x) (fst x) l) traces [] (λ l o b → cong (λ d → outcome (trace b d l ∷ []) exhausted) (++-[] o)) u m n (rel ++ δ) ε p same)
    is : goes K (answers o) (status o) ≡ R δ u (trace a own m)
    is = trans (cong (λ o → goes K (answers o) (status o)) found) (goes-walk K m [] ε u)

  private
    -- All successes in turn are the whole. CA23R has proved it for a client that never asks.
    in-turn-whole : (n : Nat) (δ : Decisions) (t : Tree A) (u : Tree B) → let O = walk traces n [] δ t in placed (goes (R δ u) (answers O) (status O)) exhausted done ≡ flat (whole W n δ t u)
    in-turn-whole n δ t u = trans (sym (trans (cong (λ s → but-first (afresh δ u) (λ x → afresh δ u x) s exhausted) (trans (successes-mean n [] δ t exhausted done) (placed-alone O)))
        (but-first-means (afresh δ u) (λ x → afresh δ u x) (R δ u) (answers O) (status O) (afresh-means δ u) (all-afresh (answers O)) exhausted)))
      (Engine.serving-right go W gives (λ _ → false) n δ t u u (λ h m own ε p a → refl) (never (answers O)))
      where
      O = walk traces n [] δ t
      all-afresh : (xs : List (Trace A)) → All (λ x → Means (afresh δ u x) (R δ u x)) xs
      all-afresh []       = tt
      all-afresh (x ∷ xs) = afresh-means δ u x , all-afresh xs
      never : (xs : List (Trace A)) → All (Engine.Kept go W gives (λ _ → false) δ u) xs
      never []       = tt
      never (x ∷ xs) = (λ ()) , never xs

  joining-right : (relevant : ID → Bool) (n : Nat) (δ : Decisions) (t : Tree A) (u : Tree B) → Notes relevant u → joining relevant n δ t u ≡ flat (whole W n δ t u)
  joining-right relevant n δ t u all = by (records-right all n [] [] (record-at n []) t (n , ≤-refl n , refl) (agree-refl (keys u) δ))
    where
    open Successes {A} {B} relevant δ u
    O = walk traces n [] δ t
    by : Records (with-records n [] [] δ (record-at n []) t) O → joining relevant n δ t u ≡ flat (whole W n δ t u)
    by (xs , means , same , good) =
      trans (cong (λ s → but-first (λ x → afresh δ u (fst x)) (λ x → listed δ (snd x) (fst x)) s exhausted) (trans (means exhausted done) (placed-alone (outcome xs (status O)))))
      (trans (but-first-means (λ x → afresh δ u (fst x)) (λ x → listed δ (snd x) (fst x)) (λ x → R δ u (fst x)) xs (status O) (λ x → afresh-means δ u (fst x)) (meant xs good) exhausted)
      (trans (cong (λ o → placed o exhausted done) (trans (goes-firsts xs (status O)) (cong (λ ys → goes (R δ u) ys (status O)) same))) (in-turn-whole n δ t u)))
      where
      meant : (xs : List (Trace A × Record B)) → All Good xs → All (λ x → Means (listed δ (snd x) (fst x)) (R δ u (fst x))) xs
      meant []       a       = tt
      meant (x ∷ xs) (g , a) = listed-means relevant δ u x g , meant xs a
      goes-firsts : (xs : List (Trace A × Record B)) (s : Status) → goes (λ x → R δ u (fst x)) xs s ≡ goes (R δ u) (firsts xs) s
      goes-firsts []       s = refl
      goes-firsts (x ∷ xs) s = cong (join (R δ u (fst x))) (goes-firsts xs s)

  -- For all trees, all fuel and all decisions of the caller, without a premise
  in-scope-right : (t : Tree A) (u : Tree B) (n : Nat) (δ : Decisions) → in-scope n δ t u ≡ flat (over W n δ (pair t u))
  in-scope-right t u n δ = trans (joining-right (its-keys v) n δ t v (its-keys-notes v)) (cong flat (kept-part (λ m o x → W m (o ++ δ) (fst x) (snd x)) n δ u t))
    where v = trimmed n δ u

------------------------------------------------------------------------
-- A search that goes on, and the state of every pair

module _ (t : Tree A) (u : Tree B) (n : Nat) (δ : Decisions) where

  scope-search : (more : A × B → Tree C) → Joining.in-scope (going-on more) n δ t u ≡ flat (search n δ (pair t u >>=ᵀ more))
  scope-search more = trans (in-scope-right (going-on more) (searching more) (going-on-gives more) t u n δ) (cong flat (over-search more n δ (pair t u)))

  scope-decoded : (more : A × B → Tree C) → decode (Joining.in-scope (going-on more) n δ t u) ≡ search n δ (pair t u >>=ᵀ more)
  scope-decoded more = trans (cong decode (scope-search more)) (encoded (answers o) (status o))
    where o = search n δ (pair t u >>=ᵀ more)

  scope-states : Joining.in-scope tracing n δ t u ≡ flat (on-answers (from-caller δ) (traced n δ (pair t u)))
  scope-states = trans (in-scope-right tracing its-state tracing-gives t u n δ) (cong flat (over-traces n δ (pair t u)))
