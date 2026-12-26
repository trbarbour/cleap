{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23R, where the permission to use the record comes from, and what a client gets that
-- goes on. The source may say that the trees share no key. If it doesn't, there may be a test of
-- the trees: one for all successes, or one at each of them. With neither, it is the ordinary search.
module CA23R.Routes where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime
open import Kics.Types hiding (pair)
open import Meaning.Demand using (Ctx ; nat ; _⊗_ ; Exp)
open import Link.Read using (Envᴸ ; insideᴺ)
open import Link.Translate using (Tr)
open import CA13A.Agreement using (encode ; encoded ; decoded ; onto ; walk-appends ; appended-decodes)
open import CA13A.Stream using (Stream ; yield ; done ; decode ; appended) renaming (walk to search-on)
open import CA13I.Keys using (keys ; Agree)
open import CA13I.Replay using (Trace ; trace ; made ; traced ; each-of ; on-answers)
open import CA20L.Priced using (walk ; walkC ; traces ; joined ; walk-traced)
open import CA20L.Product using (Separate ; pair)
open import CA21N.Split using (Known ; Regions ; Own ; Holds ; Foreign-to ; Parted ; parted ; split)
open import CA22J.Continue using (Client ; searching)
open import CA22J.Flow using (Next ; placed)
open import CA22K.Condition using (Each ; Harmless ; Settled ; trimmed ; trimmed-walk ; settled-harmless ; trimmed-harmless ; separate-settled)
open import CA22K.Tests using (settled ; settled-sound ; clear ; clear-sound ; distinct ; distinct-all)
open import CA22N.Bridge using (fields-separate)
open import CA23R.Streams
open import CA23R.Serve

private variable
  A B C : Set

------------------------------------------------------------------------
-- What to do when nothing is known of the two trees

data Check : Set where
  no-check  : Check   -- search
  one-check : Check   -- compare the keys of both trees, once
  each-time : Check   -- compare what each first success has decided

module Clients {A B C : Set} (go : Going A B C) where
  open Engine go

  -- For trees without a common key
  apart : Nat → Decisions → Tree A → Tree B → Stream C
  apart n δ t u = serving (λ _ → true) n δ t u u

  -- For any trees. No check is made before the first success has been served.
  unknown : Check → Nat → Decisions → Tree A → Tree B → Stream C
  unknown no-check  n δ t u = serving (λ _ → false) n δ t u u
  unknown one-check n δ t u = shareᴸ (trimmed n δ u) λ v → shareᴸ (settled δ (trimmed n δ t) v) λ c → serving (λ _ → c) n δ t u v
  unknown each-time n δ t u = shareᴸ (trimmed n δ u) λ v → shareᴸ (distinct v) λ ks → serving (λ own → clear own ks) n δ t u v

  -- For a tree of pairs that is no pair of trees
  plainly : Nat → Decisions → Tree (A × B) → Stream C
  plainly n δ t = through (λ m ε x → go m ε (fst x) (snd x)) n δ t exhausted done

-- The same client, for a tree of pairs
over : Client A B C → Nat → Decisions → Tree (A × B) → Outcome C
over W n δ t = walk (λ m o x → W m (o ++ δ) (fst x) (snd x)) n [] δ t

flat : Outcome C → Stream C
flat o = encode (answers o) (status o)

module _ {A B C : Set} (go : Going A B C) (W : Client A B C) (gives : Gives go W) where
  open Engine go
  open Clients go

  private
    -- CA22K's condition, in the terms of the walk
    harmless-kept : (n : Nat) (δ : Decisions) (t : Tree A) (v : Tree B) (allow : Decisions → Bool) → Harmless n δ t v → All (Kept W gives allow δ v) (answers (walk traces n [] δ t))
    harmless-kept n δ t v allow h = go′ (walk traces n [] δ t) (walk-traced n δ t)
      where
      all : (xs : List (Trace A)) → Each (λ x → Agree (keys v) δ (made x ++ δ)) xs → All (Kept W gives allow δ v) xs
      all []       e       = tt
      all (x ∷ xs) (e , a) = (λ _ → e) , all xs a
      go′ : (o : Outcome (Trace A)) → o ≡ traced n δ t → All (Kept W gives allow δ v) (answers o)
      go′ o refl = all (answers o) h

    each-kept : (allow : Decisions → Bool) (δ : Decisions) (v : Tree B) → ((own : Decisions) → allow own ≡ true → Agree (keys v) δ (own ++ δ)) → (xs : List (Trace A)) → All (Kept W gives allow δ v) xs
    each-kept allow δ v f []       = tt
    each-kept allow δ v f (x ∷ xs) = f (made x) , each-kept allow δ v f xs

    itself : (n : Nat) (δ : Decisions) (u : Tree B) → Stands W gives n δ u u
    itself n δ u h m own ε p a = refl

    reached : (n : Nat) (δ : Decisions) (u : Tree B) → Stands W gives n δ u (trimmed n δ u)
    reached n δ u h m own ε p a = trimmed-walk h u n m own δ ε p a

    never : {X : Set} → false ≡ true → X
    never ()

  apart-right : (t : Tree A) (u : Tree B) → Separate t u → (n : Nat) (δ : Decisions) → apart n δ t u ≡ flat (over W n δ (pair t u))
  apart-right t u s n δ = serving-right W gives (λ _ → true) n δ t u u (itself n δ u) (harmless-kept n δ t u _ (settled-harmless δ n t u (separate-settled δ t u s)))

  unknown-right : (c : Check) (t : Tree A) (u : Tree B) (n : Nat) (δ : Decisions) → unknown c n δ t u ≡ flat (over W n δ (pair t u))
  unknown-right no-check  t u n δ = serving-right W gives (λ _ → false) n δ t u u (itself n δ u) (each-kept _ δ u (λ _ → never) (answers (walk traces n [] δ t)))
  unknown-right one-check t u n δ = by (settled δ (trimmed n δ t) v) refl
    where
    v = trimmed n δ u
    by : (c : Bool) → settled δ (trimmed n δ t) v ≡ c → serving (λ _ → c) n δ t u v ≡ flat (over W n δ (pair t u))
    by true  e = serving-right W gives (λ _ → true) n δ t u v (reached n δ u) (harmless-kept n δ t v _
      (trimmed-harmless n δ t v (settled-harmless δ n (trimmed n δ t) v (settled-sound δ (trimmed n δ t) v e))))
    by false e = serving-right W gives (λ _ → false) n δ t u v (reached n δ u) (each-kept _ δ v (λ _ → never) (answers (walk traces n [] δ t)))
  unknown-right each-time t u n δ = serving-right W gives (λ own → clear own (distinct v)) n δ t u v (reached n δ u)
    (each-kept _ δ v (λ own → clear-sound δ own v (distinct v) (distinct-all v)) (answers (walk traces n [] δ t)))
    where v = trimmed n δ u

  plainly-right : (t : Tree (A × B)) (n : Nat) (δ : Decisions) → plainly n δ t ≡ flat (over W n δ t)
  plainly-right t n δ = trans (through-means δ (λ m ε x → go m ε (fst x) (snd x)) (λ m o x → W m (o ++ δ) (fst x) (snd x)) (λ m o x → gives m (o ++ δ) (fst x) (snd x)) n [] t exhausted done)
    (placed-alone (over W n δ t))

------------------------------------------------------------------------
-- The whole client. The source's verdict comes first, and the check is asked only after a no.

module Joined {C : Set} (go : Going Nat Nat C) where
  open Clients go

  routed : Bool → Check → Nat → Decisions → Pairᴸ → Stream C
  routed true  c n δ (pairᴸ a b)     = apart n δ (observeNat a) (observeNat b)
  routed true  c n δ (choiceᴾ i l r) = plainly n δ (observePair (choiceᴾ i l r))
  routed true  c n δ failᴾ           = plainly n δ (observePair failᴾ)
  routed false c n δ (pairᴸ a b)     = unknown c n δ (observeNat a) (observeNat b)
  routed false c n δ (choiceᴾ i l r) = plainly n δ (observePair (choiceᴾ i l r))
  routed false c n δ failᴾ           = plainly n δ (observePair failᴾ)

module _ {C : Set} (go : Going Nat Nat C) (W : Client Nat Nat C) (gives : Gives go W) where
  open Joined go

  -- After a no there is no premise.
  no-right : (c : Check) (n : Nat) (δ : Decisions) (t : Pairᴸ) → routed false c n δ t ≡ flat (over W n δ (observePair t))
  no-right c n δ (pairᴸ a b)     = unknown-right go W gives c (observeNat a) (observeNat b) n δ
  no-right c n δ (choiceᴾ i l r) = plainly-right go W gives (observePair (choiceᴾ i l r)) n δ
  no-right c n δ failᴾ           = plainly-right go W gives (observePair failᴾ) n δ

  yes-right : (c : Check) (n : Nat) (δ : Decisions) (t : Pairᴸ) → Parted (nat ⊗ nat) t → routed true c n δ t ≡ flat (over W n δ (observePair t))
  yes-right c n δ (pairᴸ a b) (p , q , e , no) = apart-right go W gives (observeNat a) (observeNat b) (fields-separate a b λ i x y → no i (at (λ { (pairᴸ x _) → x ; _ → failᴺ }) e x) (at (λ { (pairᴸ _ y) → y ; _ → failᴺ }) e y)) n δ
    where
    at : {s t : Pairᴸ} (g : Pairᴸ → Natᴸ) → s ≡ t → {i : ID} → insideᴺ i (g s) → insideᴺ i (g t)
    at g refl o = o
  yes-right c n δ (choiceᴾ i l r) p = plainly-right go W gives (observePair (choiceᴾ i l r)) n δ
  yes-right c n δ failᴾ           p = plainly-right go W gives (observePair failᴾ) n δ

  -- For every translated term and every environment of which the caller proves what it holds.
  -- `Own`, `Holds` and `Foreign-to` are that proof, and they stay premises.
  routed-right : {Γ : Ctx} {e : Exp Γ (nat ⊗ nat)} {g : Envᴸ Γ → Pairᴸ} {R : _} → Tr Γ (nat ⊗ nat) e g R
               → (k : Nat) (rs : Regions k) (ks : Known Γ k) (γ : Envᴸ Γ) → Own k rs → Holds Γ k rs ks γ → Foreign-to k rs R
               → (c : Check) (n : Nat) (δ : Decisions) → routed (split k e ks) c n δ (g γ) ≡ flat (over W n δ (observePair (g γ)))
  routed-right {e = e} {g} t k rs ks γ own holds foreign c n δ = by (split k e ks) refl
    where
    by : (d : Bool) → split k e ks ≡ d → routed d c n δ (g γ) ≡ flat (over W n δ (observePair (g γ)))
    by true  yes = yes-right c n δ (g γ) (parted t k rs ks γ own holds foreign yes)
    by false _   = no-right c n δ (g γ)

------------------------------------------------------------------------
-- Two clients: one that hands out each pair with its state, and one that searches a third tree

tracing : Going A B (Trace (A × B))
tracing m ε a b p next = yield (trace (a , b) ε m) (next p)

its-state : Client A B (Trace (A × B))
its-state m ε a b = outcome (trace (a , b) ε m ∷ []) exhausted

tracing-gives : Gives {A} {B} tracing its-state
tracing-gives m ε a b exhausted next = refl
tracing-gives m ε a b cut       next = refl

going-on : (A × B → Tree C) → Going A B C
going-on k m ε a b = search-on m ε (k (a , b))

going-on-gives : (k : A × B → Tree C) → Gives (going-on k) (searching k)
going-on-gives k n δ a b p next = trans (walk-appends n δ t p next)
  (cong (λ s → onto p s next) (trans (sym (decoded (appended n δ t))) (cong (λ o → encode (answers o) (status o)) (appended-decodes n δ t))))
  where t = k (a , b)

-- The states are those of the search: CA13I's traces, with the caller's decisions put below.
from-caller : Decisions → Trace A → Trace A
from-caller δ (trace a own m) = trace a (own ++ δ) m

over-traces : (n : Nat) (δ : Decisions) (t : Tree (A × B)) → over its-state n δ t ≡ on-answers (from-caller δ) (traced n δ t)
over-traces n δ t = trans (sym (goes-walk (λ x → outcome (from-caller δ x ∷ []) exhausted) n [] δ t)) (trans (all (answers O) (status O)) (cong (on-answers (from-caller δ)) (walk-traced n δ t)))
  where
  O = walk traces n [] δ t
  all : (xs : List (Trace _)) (s : Status) → goes (λ x → outcome (from-caller δ x ∷ []) exhausted) xs s ≡ outcome (each-of (from-caller δ) xs) s
  all []       s = refl
  all (x ∷ xs) s = cong (λ o → outcome (from-caller δ x ∷ answers o) (status o)) (all xs s)

private
  search-from  : (k : A → Tree C) (n : Nat) (own δ : Decisions) (t : Tree A) → walk (λ m o a → search m (o ++ δ) (k a)) n own (own ++ δ) t ≡ search n (own ++ δ) (t >>=ᵀ k)
  search-fromC : (d : Maybe Bool) (k : A → Tree C) (n : Nat) (own δ : Decisions) (i : ID) (l r : Tree A) → walkC (λ m o a → search m (o ++ δ) (k a)) d n own (own ++ δ) i l r ≡ searchC d n (own ++ δ) i (l >>=ᵀ k) (r >>=ᵀ k)
  search-from k n own δ (ret a)        = refl
  search-from k n own δ (choice i l r) = search-fromC (decided i (own ++ δ)) k n own δ i l r
  search-from k n own δ fail           = refl
  search-fromC (just false) k n       own δ i l r = search-from k n own δ l
  search-fromC (just true)  k n       own δ i l r = search-from k n own δ r
  search-fromC nothing      k zero    own δ i l r = refl
  search-fromC nothing      k (suc n) own δ i l r = joined (search-from k n ((i , false) ∷ own) δ l) (search-from k n ((i , true) ∷ own) δ r)

over-search : (k : A × B → Tree C) (n : Nat) (δ : Decisions) (t : Tree (A × B)) → over (searching k) n δ t ≡ search n δ (t >>=ᵀ k)
over-search k n δ t = search-from k n [] δ t

------------------------------------------------------------------------
-- The two theorems for the whole client

module _ {Γ : Ctx} {e : Exp Γ (nat ⊗ nat)} {g : Envᴸ Γ → Pairᴸ} {R : _} (t : Tr Γ (nat ⊗ nat) e g R)
  (k : Nat) (rs : Regions k) (ks : Known Γ k) (γ : Envᴸ Γ) (own : Own k rs) (holds : Holds Γ k rs ks γ) (foreign : Foreign-to k rs R)
  (c : Check) (n : Nat) (δ : Decisions) where

  -- Every pair comes with the decisions and the fuel that the ordinary search has there.
  states-right : Joined.routed tracing (split k e ks) c n δ (g γ) ≡ flat (on-answers (from-caller δ) (traced n δ (observePair (g γ))))
  states-right = trans (routed-right tracing its-state tracing-gives t k rs ks γ own holds foreign c n δ) (cong flat (over-traces n δ (observePair (g γ))))

  -- And a search that goes on from there is the search of the whole program.
  joined-right : (more : Nat × Nat → Tree C) → Joined.routed (going-on more) (split k e ks) c n δ (g γ) ≡ flat (search n δ (observePair (g γ) >>=ᵀ more))
  joined-right more = trans (routed-right (going-on more) (searching more) (going-on-gives more) t k rs ks γ own holds foreign c n δ) (cong flat (over-search more n δ (observePair (g γ))))

  joined-search : (more : Nat × Nat → Tree C) → decode (Joined.routed (going-on more) (split k e ks) c n δ (g γ)) ≡ search n δ (observePair (g γ) >>=ᵀ more)
  joined-search more = trans (cong decode (joined-right more)) (encoded (answers o) (status o))
    where o = search n δ (observePair (g γ) >>=ᵀ more)

-- The same for two trees with no source at hand
unknown-search : (more : A × B → Tree C) (c : Check) (t : Tree A) (u : Tree B) (n : Nat) (δ : Decisions) → Clients.unknown (going-on more) c n δ t u ≡ flat (search n δ (pair t u >>=ᵀ more))
unknown-search more c t u n δ = trans (unknown-right (going-on more) (searching more) (going-on-gives more) c t u n δ) (cong flat (over-search more n δ (pair t u)))

unknown-states : (c : Check) (t : Tree A) (u : Tree B) (n : Nat) (δ : Decisions) → Clients.unknown tracing c n δ t u ≡ flat (on-answers (from-caller δ) (traced n δ (pair t u)))
unknown-states c t u n δ = trans (unknown-right tracing its-state tracing-gives c t u n δ) (cong flat (over-traces n δ (pair t u)))
