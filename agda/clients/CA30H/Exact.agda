{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30H, the theorems: a batch gives for each number what CA29G gives for it alone, in the
-- same place, for all lists of numbers, with repeats and numbers past the end.
module CA30H.Exact where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime using (ID ; Decisions ; Tree ; ret ; choice ; fail ; decided)
open import CA13H.Language using (Val)
open import CA14C.Program using (Keys ; Bits ; map)
open import CA15A.Translate using (row)
open import CA19B.Plan using (Plan ; tree)
open import CA20C.Assign using (assigned ; fate ; fateC ; side)
open import CA20C.Ends using (End ; step)
open import CA20C.Partition using (Covers)
open import CA22G.Exact using (_!_)
open import CA25F.Exact using (successes)
open import CA25F.Select using (Won ; selected)
open import CA27P.Blocks using (chosen ; served)
open import CA27P.Merge
open import CA29G.Exact using (route-exact ; as-CA25F)
open import CA29G.Route
open import CA30H.Batch

private variable
  A P Q R S X : Set

------------------------------------------------------------------------
-- 1. Batches that answer each question as `f` does

Each : Batch Q R → (Q → R) → Set
Each {Q = Q} b f = (qs : List Q) → b qs ≡ own f qs

own-same : {f g : Q → R} → ((q : Q) → f q ≡ g q) → Each (own f) g
own-same h []       = refl
own-same {f = f} {g} h (q ∷ qs) = pair (h q) (own-same h qs)
  where
  pair : {r r′ : _} {as bs : Answers _ qs} → r ≡ r′ → as ≡ bs → _≡_ {A = _ × _} (r , as) (r′ , bs)
  pair refl refl = refl

as-map : (f : Q → R) (qs : List Q) → listed qs (own f qs) ≡ map f qs
as-map f []       = refl
as-map f (q ∷ qs) = cong (f q ∷_) (as-map f qs)

on-sides : (P → R) → (S → R) → P ⊎ S → R
on-sides f g (inl p) = f p
on-sides f g (inr s) = g s

onto-own : (g : Q → P) (f : P → R) (qs : List Q) → onto g qs (own f (map g qs)) ≡ own (λ q → f (g q)) qs
onto-own g f []       = refl
onto-own g f (q ∷ qs) = cong (f (g q) ,_) (onto-own g f qs)

finish-own : (g : Q → R → S) (f : Q → R) (qs : List Q) → finish g qs (own f qs) ≡ own (λ q → g q (f q)) qs
finish-own g f []       = refl
finish-own g f (q ∷ qs) = cong (g q (f q) ,_) (finish-own g f qs)

woven-own : (f : P → R) (g : S → R) (qs : List (P ⊎ S)) → woven qs (own f (lefts qs)) (own g (rights qs)) ≡ own (on-sides f g) qs
woven-own f g []           = refl
woven-own f g (inl p ∷ qs) = cong (f p ,_) (woven-own f g qs)
woven-own f g (inr s ∷ qs) = cong (g s ,_) (woven-own f g qs)

if-asked-each : (b : Batch Q R) (f : Q → R) → Each b f → Each (if-asked b) f
if-asked-each b f h []       = refl
if-asked-each b f h (q ∷ qs) = h (q ∷ qs)

divided-each : (d : Q → P ⊎ S) (b : Batch P R) (c : Batch S R) (f : P → R) (g : S → R) → Each b f → Each c g → Each (divided d b c) (λ q → on-sides f g (d q))
divided-each d b c f g h k qs = trans (cong (onto d qs) (trans (two (woven (map d qs)) (if-asked-each b f h (lefts (map d qs))) (if-asked-each c g k (rights (map d qs)))) (woven-own f g (map d qs)))) (onto-own d (on-sides f g) qs)
  where
  two : {X Y Z : Set} (w : X → Y → Z) {x x′ : X} {y y′ : Y} → x ≡ x′ → y ≡ y′ → w x y ≡ w x′ y′
  two w refl refl = refl

------------------------------------------------------------------------
-- 2. Rows

module _ {n : Nat} {X R : Set} where

  after : (Val n → List (Weighed X) → Nat → Maybe R) → Maybe (Spot n X) → Maybe R
  after g nothing              = nothing
  after g (just (spot θ xs k)) = g θ xs k

picks-each : (n : Nat) (bs : List (Solved n (Weighed X))) (next : Next n X R) (g : Val n → List (Weighed X) → Nat → Maybe R)
           → ((θ : Val n) (xs : List (Weighed X)) → Each (next θ xs) (g θ xs)) → Each (picks n bs next) (λ k → after g (pick n bs k))
picks-each zero    bs next g h ks = trans (divided-each (below (weight (labels bs))) (next tt (labels bs)) nobody (g tt (labels bs)) (λ _ → nothing) (h tt (labels bs)) (λ _ → refl) ks)
  (own-same (λ k → on k (k < weight (labels bs)) refl) ks)
  where
  on : (k : Nat) (b : Bool) → (k < weight (labels bs)) ≡ b → on-sides (g tt (labels bs)) (λ _ → nothing) (below (weight (labels bs)) k) ≡ after g (if-below (k < weight (labels bs)) (spot tt (labels bs) k))
  on k b e with k < weight (labels bs)
  ... | true  = refl
  ... | false = refl
picks-each {X = X} {R} (suc n) bs next g h ks = trans (picks-each n (map aside bs) _ inner each ks) (own-same (λ k → on (pick n (map aside bs) k)) ks)
  where
  inner : Val n → List (Weighed (Later n X)) → Nat → Maybe R
  inner θ xs k = on-sides (g (θ , false) (going n θ false xs)) (g (θ , true) (going n θ true xs)) (below (weight (going n θ false xs)) k)
  each : (θ : Val n) (xs : List (Weighed (Later n X))) → Each (halved n θ (going n θ false xs) (going n θ true xs) next) (inner θ xs)
  each θ xs = divided-each (below (weight (going n θ false xs))) (next (θ , false) (going n θ false xs)) (next (θ , true) (going n θ true xs)) (g (θ , false) (going n θ false xs)) (g (θ , true) (going n θ true xs)) (h (θ , false) _) (h (θ , true) _)
  on : (s : Maybe (Spot n (Later n X))) → after inner s ≡ after g (narrow n s)
  on nothing              = refl
  on (just (spot θ xs k)) with k < weight (going n θ false xs)
  ... | true  = refl
  ... | false = refl

rows-each : (m : Nat) (bs : List (Solved m (Weighed X))) → Each (rows-of m bs) (chosen m bs)
rows-each m bs ks = trans (picks-each m bs (λ θ → at-row (row m θ)) (λ θ xs k → named (row m θ) (xs ! k)) (λ θ xs _ → refl) ks) (own-same (λ k → on (pick m bs k)) ks)
  where
  on : (s : Maybe (Spot m _)) → after (λ θ xs k → named (row m θ) (xs ! k)) s ≡ served m s
  on nothing = refl
  on (just (spot θ xs k)) with xs ! k
  ... | nothing = refl
  ... | just _  = refl

------------------------------------------------------------------------
-- 3. Ends

fates-each  : (f : Nat) (δ : Decisions) (t : Tree A) → Each (fates f δ t) (λ α → fate α f δ t)
fatesC-each : (c : Maybe Bool) (f : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → Each (fatesC c f δ i l r) (λ α → fateC α c f δ i l r)
fates-each f δ (ret v)        αs = refl
fates-each f δ fail           αs = refl
fates-each f δ (choice i l r) αs = fatesC-each (decided i δ) f δ i l r αs
fatesC-each (just false) f       δ i l r αs = fates-each f δ l αs
fatesC-each (just true)  f       δ i l r αs = fates-each f δ r αs
fatesC-each nothing      zero    δ i l r αs = refl
fatesC-each nothing      (suc f) δ i l r αs = trans (divided-each (turn i) _ _ (λ α → step i false (fate α f ((i , false) ∷ δ) l)) (λ α → step i true (fate α f ((i , true) ∷ δ) r))
    (λ αs → trans (cong (finish _ αs) (fates-each f ((i , false) ∷ δ) l αs)) (finish-own _ _ αs)) (λ αs → trans (cong (finish _ αs) (fates-each f ((i , true) ∷ δ) r αs)) (finish-own _ _ αs)) αs)
  (own-same on αs)
  where
  on : (α : ID → Bool) → on-sides (λ α → step i false (fate α f ((i , false) ∷ δ) l)) (λ α → step i true (fate α f ((i , true) ∷ δ) r)) (turn i α)
     ≡ step i (α i) (side (α i) (fate α f ((i , false) ∷ δ) l) (fate α f ((i , true) ∷ δ) r))
  on α with α i
  ... | false = refl
  ... | true  = refl

------------------------------------------------------------------------
-- 4. Both together

module _ {A : Set} (m : Nat) (ws : Keys m) (δ : Decisions) (f : Nat) (p : Plan A) where

  replays-each : Each (replays m ws δ f p) (replayed m ws δ f p)
  replays-each ρs = trans (cong (onto (assigned m ws δ) ρs) (fates-each f δ (tree p) (map (assigned m ws δ) ρs))) (onto-own (assigned m ws δ) _ ρs)

  routes-each : Each (routes m ws δ f p {X = X}) (with-route m ws δ f p)
  routes-each {X = X} rs = trans (divided-each (found m ws δ f p) nobody _ (λ _ → nothing) (λ ρ → with-end m ws δ f p ρ (replayed m ws δ f p ρ)) (λ _ → refl)
      (λ ρs → trans (cong (finish (with-end m ws δ f p) ρs) (replays-each ρs)) (finish-own (with-end m ws δ f p) (replayed m ws δ f p) ρs)) rs) (own-same on rs)
    where
    on : (r : Maybe (Bits m × X)) → on-sides (λ _ → nothing) (λ ρ → with-end m ws δ f p ρ (replayed m ws δ f p ρ)) (found m ws δ f p r) ≡ with-route m ws δ f p r
    on nothing  = refl
    on (just _) = refl

  -- For every list of numbers, and any solved blocks
  batch-exact : (bs : List (Solved m (Weighed (Bits m → A)))) (ks : List Nat) → routed-all m ws δ f p bs ks ≡ map (routed m ws δ f p bs) ks
  batch-exact bs ks = trans (as-one (listed ks (rows-of m bs ks))) (trans (cong (map (with-route m ws δ f p)) (trans (cong (listed ks) (rows-each m bs ks)) (as-map (chosen m bs) ks))) (twice ks))
    where
    as-one : (rs : List (Maybe (Bits m × (Bits m → A)))) → listed rs (routes m ws δ f p rs) ≡ map (with-route m ws δ f p) rs
    as-one rs = trans (cong (listed rs) (routes-each rs)) (as-map (with-route m ws δ f p) rs)
    twice : (ks : List Nat) → map (with-route m ws δ f p) (map (chosen m bs) ks) ≡ map (routed m ws δ f p bs) ks
    twice []       = refl
    twice (k ∷ ks) = cong (routed m ws δ f p bs k ∷_) (twice ks)

  private
    map-same : {g h : Nat → Maybe (Won m A)} → ((k : Nat) → g k ≡ h k) → (ks : List Nat) → map g ks ≡ map h ks
    map-same e []       = refl
    map-same e (k ∷ ks) = trans (cong (_∷ _) (e k)) (cong (_ ∷_) (map-same e ks))

  -- For the plan's own blocks they are the search's own successes with these numbers, and CA25F's
  -- selections if the request covers the plan.
  batch-successes : (ks : List Nat) → routed-all m ws δ f p (solved m ws δ f p) ks ≡ map (successes m ws f δ (tree p) !_) ks
  batch-successes ks = trans (batch-exact (solved m ws δ f p) ks) (map-same (route-exact m ws δ f p) ks)

  batch-CA25F : Covers m ws δ (tree p) → (ks : List Nat) → routed-all m ws δ f p (solved m ws δ f p) ks ≡ map (selected m ws f δ (tree p)) ks
  batch-CA25F c ks = trans (batch-exact (solved m ws δ f p) ks) (map-same (as-CA25F m ws δ f p c) ks)
