{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22J, a product of two separate trees inside a longer search. A third search starts at
-- every pair. It may depend on both values and read the keys of both trees again. It gets what
-- the search of the whole tree has there: the decisions of the second tree's way, then those of
-- the first one's, then the caller's, and the fuel that this pair has left.
module CA22J.Continue where

open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime
open import CA13I.Replay using (Trace ; trace ; traced ; goes-on ; replay ; replayed)
open import CA20L.Priced
open import CA20L.Product

private variable
  A B C X : Set

------------------------------------------------------------------------
-- The whole tree: a continuation below every pair

pair-then : (t : Tree A) (u : Tree B) (k : A × B → Tree C) → (pair t u >>=ᵀ k) ≡ (t >>=ᵀ λ a → u >>=ᵀ λ b → k (a , b))
pair-then t u k = outer t
  where
  choices : {i : ID} {l l′ r r′ : Tree C} → l ≡ l′ → r ≡ r′ → choice i l r ≡ choice i l′ r′
  choices refl refl = refl
  inner : (a : _) (u : Tree _) → ((u >>=ᵀ λ b → ret (a , b)) >>=ᵀ k) ≡ (u >>=ᵀ λ b → k (a , b))
  inner a (ret b)        = refl
  inner a (choice i l r) = choices (inner a l) (inner a r)
  inner a fail           = refl
  outer : (t : Tree _) → (pair t u >>=ᵀ k) ≡ (t >>=ᵀ λ a → u >>=ᵀ λ b → k (a , b))
  outer (ret a)        = inner a u
  outer (choice i l r) = choices (outer l) (outer r)
  outer fail           = refl

------------------------------------------------------------------------
-- The record in two parts. The rows come one by one, so a client that stops early doesn't pay
-- for the rest of the tree. The greatest price needs the whole tree, and only the status asks for it.

offers  : (Decisions → B → X) → Nat → Nat → Decisions → Decisions → Tree B → List (Nat × X)
offersC : (Decisions → B → X) → Maybe Bool → Nat → Nat → Decisions → Decisions → ID → Tree B → Tree B → List (Nat × X)
offers f n k own δ (ret b)        = (k , f own b) ∷ []
offers f n k own δ (choice i l r) = offersC f (decided i δ) n k own δ i l r
offers f n k own δ fail           = []
offersC f (just false) n       k own δ i l r = offers f n k own δ l
offersC f (just true)  n       k own δ i l r = offers f n k own δ r
offersC f nothing      zero    k own δ i l r = []
offersC f nothing      (suc n) k own δ i l r = offers f n (suc k) ((i , false) ∷ own) ((i , false) ∷ δ) l ++ offers f n (suc k) ((i , true) ∷ own) ((i , true) ∷ δ) r

priciest  : Nat → Nat → Decisions → Tree B → Nat
priciestC : Maybe Bool → Nat → Nat → Decisions → ID → Tree B → Tree B → Nat
priciest n k δ (ret b)        = k
priciest n k δ (choice i l r) = priciestC (decided i δ) n k δ i l r
priciest n k δ fail           = k
priciestC (just false) n       k δ i l r = priciest n k δ l
priciestC (just true)  n       k δ i l r = priciest n k δ r
priciestC nothing      zero    k δ i l r = suc k
priciestC nothing      (suc n) k δ i l r = larger (priciest n (suc k) ((i , false) ∷ δ) l) (priciest n (suc k) ((i , true) ∷ δ) r)

private
  appended : {xs xs′ ys ys′ : List A} → xs ≡ xs′ → ys ≡ ys′ → xs ++ ys ≡ xs′ ++ ys′
  appended refl refl = refl
  larger-of : {a a′ b b′ : Nat} → a ≡ a′ → b ≡ b′ → larger a b ≡ larger a′ b′
  larger-of refl refl = refl

offers-are  : (f : Decisions → B → X) (n k : Nat) (own δ : Decisions) (u : Tree B) → offers f n k own δ u ≡ rows (gather f n k own δ u)
offers-areC : (d : Maybe Bool) (f : Decisions → B → X) (n k : Nat) (own δ : Decisions) (i : ID) (l r : Tree B) → offersC f d n k own δ i l r ≡ rows (gatherC f d n k own δ i l r)
offers-are f n k own δ (ret b)        = refl
offers-are f n k own δ (choice i l r) = offers-areC (decided i δ) f n k own δ i l r
offers-are f n k own δ fail           = refl
offers-areC (just false) f n       k own δ i l r = offers-are f n k own δ l
offers-areC (just true)  f n       k own δ i l r = offers-are f n k own δ r
offers-areC nothing      f zero    k own δ i l r = refl
offers-areC nothing      f (suc n) k own δ i l r = appended (offers-are f n _ _ _ l) (offers-are f n _ _ _ r)

priciest-is  : (f : Decisions → B → X) (n k : Nat) (own δ : Decisions) (u : Tree B) → priciest n k δ u ≡ greatest (gather f n k own δ u)
priciest-isC : (d : Maybe Bool) (f : Decisions → B → X) (n k : Nat) (own δ : Decisions) (i : ID) (l r : Tree B) → priciestC d n k δ i l r ≡ greatest (gatherC f d n k own δ i l r)
priciest-is f n k own δ (ret b)        = refl
priciest-is f n k own δ (choice i l r) = priciest-isC (decided i δ) f n k own δ i l r
priciest-is f n k own δ fail           = refl
priciest-isC (just false) f n       k own δ i l r = priciest-is f n k own δ l
priciest-isC (just true)  f n       k own δ i l r = priciest-is f n k own δ r
priciest-isC nothing      f zero    k own δ i l r = refl
priciest-isC nothing      f (suc n) k own δ i l r = larger-of (priciest-is f n _ _ _ l) (priciest-is f n _ _ _ r)

------------------------------------------------------------------------
-- The product with a client at every pair. The client gets the fuel that is left and ALL
-- decisions of the place, the newest first.

Client : Set → Set → Set → Set
Client A B C = Nat → Decisions → A → B → Outcome C

capped : Bool → Status
capped true  = cut
capped false = exhausted

serve  : (Nat → X → Outcome C) → Nat → Status → List (Nat × X) → Outcome C
serveB : Bool → (Nat → X → Outcome C) → Nat → Status → Nat → X → List (Nat × X) → Outcome C
serve use m s []             = outcome [] s
serve use m s ((p , x) ∷ xs) = serveB (m < p) use m s p x xs
serveB true  use m s p x xs = serve use m s xs
serveB false use m s p x xs = join (use (m - p) x) (serve use m s xs)

with-way : Decisions → B → Decisions × B
with-way own b = own , b

continued : Client A B C → Nat → Decisions → Tree A → Tree B → Outcome C
continued go n δ t u =
  shareᴸ (offers with-way n 0 [] δ u) λ rs → shareᴸ (priciest n 0 δ u) λ g →
  walk (λ m own a → shareᴸ (own ++ δ) λ ε → serve (λ left x → go left (fst x ++ ε) a (snd x)) m (capped (m < g)) rs) n [] δ t

------------------------------------------------------------------------
-- Going on from a join of two results

private
  both-assoc : (p q r : Status) → both p (both q r) ≡ both (both p q) r
  both-assoc exhausted q r = refl
  both-assoc cut       q r = refl

  both-swap : (p q r : Status) → both p (both q r) ≡ both q (both p r)
  both-swap exhausted q         r = refl
  both-swap cut       exhausted r = refl
  both-swap cut       cut       r = refl

  ++-assoc : (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
  ++-assoc []       ys zs = refl
  ++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

  outcomes : {xs ys : List A} {p q : Status} → xs ≡ ys → p ≡ q → outcome xs p ≡ outcome ys q
  outcomes refl refl = refl

  join-assoc : (o p q : Outcome A) → join o (join p q) ≡ join (join o p) q
  join-assoc o p q = outcomes (sym (++-assoc (answers o) (answers p) (answers q))) (both-assoc (status o) (status p) (status q))

  -- A status moves past the answers.
  later : (δ : Decisions) (k : A → Tree B) (ys : List (Trace A)) (p q : Status) → goes-on δ k ys (both p q) ≡ join (outcome [] p) (goes-on δ k ys q)
  later δ k []                 p q = refl
  later δ k (trace v Δ g ∷ ys) p q = trans (cong (join o) (later δ k ys p q)) (outcomes refl (both-swap (status o) p (status (goes-on δ k ys q))))
    where o = search g (Δ ++ δ) (k v)

  goes-on-both : (δ : Decisions) (k : A → Tree B) (xs ys : List (Trace A)) (p q : Status) → goes-on δ k (xs ++ ys) (both p q) ≡ join (goes-on δ k xs p) (goes-on δ k ys q)
  goes-on-both δ k []                 ys p q = later δ k ys p q
  goes-on-both δ k (trace v Δ g ∷ xs) ys p q = trans (cong (join (search g (Δ ++ δ) (k v))) (goes-on-both δ k xs ys p q))
    (join-assoc (search g (Δ ++ δ) (k v)) (goes-on δ k xs p) (goes-on δ k ys q))

  -- So a replay of a walk's traces is a walk that replays at each place.
  replay-walk  : (δ₀ : Decisions) (k : B → Tree C) (h : Worker A (Trace B)) (n : Nat) (own δ : Decisions) (t : Tree A)
               → replay δ₀ k (walk h n own δ t) ≡ walk (λ m own a → replay δ₀ k (h m own a)) n own δ t
  replay-walkC : (d : Maybe Bool) (δ₀ : Decisions) (k : B → Tree C) (h : Worker A (Trace B)) (n : Nat) (own δ : Decisions) (i : ID) (l r : Tree A)
               → replay δ₀ k (walkC h d n own δ i l r) ≡ walkC (λ m own a → replay δ₀ k (h m own a)) d n own δ i l r
  replay-walk δ₀ k h n own δ (ret a)        = refl
  replay-walk δ₀ k h n own δ (choice i l r) = replay-walkC (decided i δ) δ₀ k h n own δ i l r
  replay-walk δ₀ k h n own δ fail           = refl
  replay-walkC (just false) δ₀ k h n       own δ i l r = replay-walk δ₀ k h n own δ l
  replay-walkC (just true)  δ₀ k h n       own δ i l r = replay-walk δ₀ k h n own δ r
  replay-walkC nothing      δ₀ k h zero    own δ i l r = refl
  replay-walkC nothing      δ₀ k h (suc n) own δ i l r = trans (goes-on-both δ₀ k (answers L) (answers R) (status L) (status R)) (joined (replay-walk δ₀ k h n _ _ l) (replay-walk δ₀ k h n _ _ r))
    where
    L = walk h n ((i , false) ∷ own) ((i , false) ∷ δ) l
    R = walk h n ((i , true) ∷ own) ((i , true) ∷ δ) r

  walk-same  : {h h′ : Worker A C} → ((m : Nat) (own : Decisions) (a : A) → h m own a ≡ h′ m own a) → (n : Nat) (own δ : Decisions) (t : Tree A) → walk h n own δ t ≡ walk h′ n own δ t
  walk-sameC : (d : Maybe Bool) {h h′ : Worker A C} → ((m : Nat) (own : Decisions) (a : A) → h m own a ≡ h′ m own a) → (n : Nat) (own δ : Decisions) (i : ID) (l r : Tree A) → walkC h d n own δ i l r ≡ walkC h′ d n own δ i l r
  walk-same e n own δ (ret a)        = e n own a
  walk-same e n own δ (choice i l r) = walk-sameC (decided i δ) e n own δ i l r
  walk-same e n own δ fail           = refl
  walk-sameC (just false) e n       own δ i l r = walk-same e n own δ l
  walk-sameC (just true)  e n       own δ i l r = walk-same e n own δ r
  walk-sameC nothing      e zero    own δ i l r = refl
  walk-sameC nothing      e (suc n) own δ i l r = joined (walk-same e n _ _ l) (walk-same e n _ _ r)

------------------------------------------------------------------------
-- The theorem: for any client that searches the continuation, all fuel and all decisions of the caller

Runs : Client A B C → (A × B → Tree C) → Set
Runs go k = (m : Nat) (ε : Decisions) (a : _) (b : _) → go m ε a b ≡ search m ε (k (a , b))

module _ {A B C : Set} (go : Client A B C) (k : A × B → Tree C) (runs : Runs go k) where

  private
    -- What CA20L keeps of a pair: its value, its decisions and the fuel it has left
    kept : Decisions → A → Nat → Decisions × B → Trace (A × B)
    kept own a m x = trace (a , snd x) (fst x ++ own) m

    serve-some : (δ own : Decisions) (a : A) (m : Nat) (s : Status) (xs : List (Nat × (Decisions × B)))
               → goes-on δ k (some-rows (kept own a) m xs) s ≡ serve (λ left x → go left (fst x ++ (own ++ δ)) a (snd x)) m s xs
    serve-some δ own a m s []             = refl
    serve-some δ own a m s ((p , x) ∷ xs) = by (m < p)
      where
      by : (c : Bool) → goes-on δ k (keep-row c (kept own a (m - p) x) (some-rows (kept own a) m xs)) s ≡ serveB c (λ left x → go left (fst x ++ (own ++ δ)) a (snd x)) m s p x xs
      by true  = serve-some δ own a m s xs
      by false = joined (trans (cong (λ ε → search (m - p) ε (k (a , snd x))) (++-assoc (fst x) own δ)) (sym (runs (m - p) (fst x ++ (own ++ δ)) a (snd x)))) (serve-some δ own a m s xs)

    -- `select` compares no row if the greatest price fits. The rows and the status are the same.
    all-compared : (use : Nat → Decisions × B → Trace (A × B)) (m n : Nat) (δ : Decisions) (u : Tree B) → let r = gather with-way n 0 [] δ u in
                   select use m r ≡ outcome (some-rows use m (rows r)) (capped (m < greatest r))
    all-compared use m n δ u = trans (as-spec with-way use m n 0 [] δ u) (outcomes refl (status-of (m < greatest (gather with-way n 0 [] δ u)) refl))
      where
      P = gather with-way n 0 [] δ u
      selected : (c : Bool) → status (selectB c use m (rows P)) ≡ capped c
      selected true  = refl
      selected false = refl
      status-of : (c : Bool) → (m < greatest P) ≡ c → _ ≡ capped c
      status-of c e = trans (sym (cong status (as-spec with-way use m n 0 [] δ u))) (trans (cong (λ d → status (selectB d use m (rows P))) e) (selected c))

    at-each : (n : Nat) (δ : Decisions) (u : Tree B) (m : Nat) (own : Decisions) (a : A)
            → replay δ k (select (kept own a) m (gather with-way n 0 [] δ u))
            ≡ serve (λ left x → go left (fst x ++ (own ++ δ)) a (snd x)) m (capped (m < priciest n 0 δ u)) (offers with-way n 0 [] δ u)
    at-each n δ u m own a = trans (cong (replay δ k) (all-compared (kept own a) m n δ u))
      (trans (serve-some δ own a m (capped (m < greatest P)) (rows P)) (same (sym (offers-are with-way n 0 [] δ u)) (sym (priciest-is with-way n 0 [] δ u))))
      where
      P = gather with-way n 0 [] δ u
      same : {rs rs′ : List (Nat × (Decisions × B))} {g g′ : Nat} → rs ≡ rs′ → g ≡ g′
           → serve (λ left x → go left (fst x ++ (own ++ δ)) a (snd x)) m (capped (m < g)) rs ≡ serve (λ left x → go left (fst x ++ (own ++ δ)) a (snd x)) m (capped (m < g′)) rs′
      same refl refl = refl

  continued-right : (t : Tree A) (u : Tree B) → Separate t u → (n : Nat) (δ : Decisions) → continued go n δ t u ≡ search n δ (pair t u >>=ᵀ k)
  continued-right t u s n δ = sym (trans (replayed n (pair t u) k δ) (trans (cong (replay δ k) (sym (traces-right t u s n δ)))
    (trans (replay-walk δ k (λ m own a → select (kept own a) m (gather with-way n 0 [] δ u)) n [] δ t) (walk-same (at-each n δ u) n [] δ t))))

  -- The same, for the tree with one bind after the other
  nested-right : (t : Tree A) (u : Tree B) → Separate t u → (n : Nat) (δ : Decisions) → continued go n δ t u ≡ search n δ (t >>=ᵀ λ a → u >>=ᵀ λ b → k (a , b))
  nested-right t u s n δ = trans (continued-right t u s n δ) (cong (search n δ) (pair-then t u k))

-- The client that searches
searching : (A × B → Tree C) → Client A B C
searching k m ε a b = search m ε (k (a , b))
