{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32N, the theorems. For every sequence of calls and settlings from the empty shelf:
--
--   every reply is the ordinary search's, and keeps its own places and work;
--   the shelf is within its three limits after every step, promises included;
--   a call spends at most what it was given for keys before its first pair, and nothing if it
--   only promised; a settling spends at most the nodes that the shelf was charged for;
--   what stays on the shelf is decided by the charged numbers alone (`by-numbers`);
--   the kept trees have at most twice as many constructors as were charged, and one more each.
module CA32N.ShelfRight where

open import Agda.Builtin.Nat using (_-_)
open import Kics.Base
open import Kics.Bag using (Dec ; yes ; no ; Discrete ; sym ; trans ; cong ; subst ; unique)
open import Kics.Runtime
open import CA10F.Exact using (≤-trans)
open import CA20L.Product using (pair)
open import CA22J.Continue using (Client)
open import CA22K.Condition using (trimmed ; trimmedC)
open import CA23R.Routes using (over ; flat)
open import CA13A.Stream using (Stream)
open import CA23R.Serve using (Going ; Gives)
open import CA24N.Reach using (size)
open import CA28M.Work using (Paid ; Bought ; survey ; survey-bought ; visits ; visitsC ; collected ; few-keys)
open import CA29M.Scoped using (Event ; only)
open import CA29M.Tally using (Kept)
open import CA30N.Session using (Known-keys)
open import CA30N.SessionRight using (carried-right ; carried-kept)
open import CA32N.Shelf

------------------------------------------------------------------------
-- 1. Arithmetic

private
  beyond : (x a b : Nat) → a ≤ b → x + a ≤ x + b
  beyond zero    a b p = p
  beyond (suc x) a b p = beyond x a b p

  +-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
  +-suc zero    b = refl
  +-suc (suc a) b = cong suc (+-suc a b)

  +0 : (a : Nat) → a + 0 ≡ a
  +0 zero    = refl
  +0 (suc a) = cong suc (+0 a)

  +-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  +-assoc zero    b c = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)

  exchange : (a b c : Nat) → a + (b + c) ≡ b + (a + c)
  exchange zero    b c = refl
  exchange (suc a) b c = trans (cong suc (exchange a b c)) (sym (+-suc b (a + c)))

  more : (a b : Nat) → b ≤ a + b
  more zero    b = ≤-refl b
  more (suc a) b = ≤-suc b (a + b) (more a b)

  added : (a b c d : Nat) → a ≤ b → c ≤ d → a + c ≤ b + d
  added zero    b       c d p q = ≤-trans c d (b + d) q (more b d)
  added (suc a) (suc b) c d p q = added a b c d p q

  minus-≤ : (a b : Nat) → a - b ≤ a
  minus-≤ a       zero    = ≤-refl a
  minus-≤ zero    (suc b) = tt
  minus-≤ (suc a) (suc b) = ≤-suc (a - b) a (minus-≤ a b)

  -- What `less-if-fits` leaves
  left-over : (x y : Nat) {z : Nat} → less-if-fits x y ≡ just z → x + z ≡ y
  left-over zero    y e = sym (cong (from y) e)
    where
    from : Nat → Maybe Nat → Nat
    from d (just x) = x
    from d nothing  = d
  left-over (suc x) (suc y) e = cong suc (left-over x y e)

------------------------------------------------------------------------
-- 2. The constructors of a kept tree. A visited node leaves itself, and a failure for what the
-- fuel or a decision leaves out.

constructors : {A : Set} → Tree A → Nat
constructors (ret _)        = 1
constructors (choice _ l r) = suc (constructors l + constructors r)
constructors fail           = 1

private variable
  B : Set

twice-and-one : (n : Nat) (δ : Decisions) (t : Tree B) → constructors (trimmed n δ t) ≤ suc (visits n δ t + visits n δ t)
twice-and-oneC : (d : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree B) → constructors (trimmedC d n δ i l r) ≤ suc (suc (suc (visitsC d n δ i l r + visitsC d n δ i l r)))
twice-and-one n δ (ret b)        = tt
twice-and-one n δ (choice i l r) = subst (λ z → constructors (trimmed n δ (choice i l r)) ≤ suc (suc z)) (sym (+-suc v v)) (twice-and-oneC (decided i δ) n δ i l r)
  where v = visitsC (decided i δ) n δ i l r
twice-and-one n δ fail           = tt
twice-and-oneC (just false) n       δ i l r = subst (_≤ suc (suc (v + v))) (sym (trans (+-suc X 0) (cong suc (+0 X)))) (twice-and-one n δ l)
  where
  v = visits n δ l
  X = constructors (trimmed n δ l)
twice-and-oneC (just true)  n       δ i l r = twice-and-one n δ r
twice-and-oneC nothing      zero    δ i l r = tt
twice-and-oneC nothing      (suc n) δ i l r = subst (constructors (trimmed n δˡ l) + constructors (trimmed n δʳ r) ≤_) shuffled
  (added (constructors (trimmed n δˡ l)) (suc (a + a)) (constructors (trimmed n δʳ r)) (suc (b + b)) (twice-and-one n δˡ l) (twice-and-one n δʳ r))
  where
  δˡ = (i , false) ∷ δ
  δʳ = (i , true) ∷ δ
  a = visits n δˡ l
  b = visits n δʳ r
  shuffled : suc (a + a) + suc (b + b) ≡ suc (suc ((a + b) + (a + b)))
  shuffled = cong suc (trans (+-suc (a + a) (b + b)) (cong suc (trans (+-assoc a a (b + b)) (trans (cong (a +_) (exchange a b b)) (sym (+-assoc a b (a + b)))))))

------------------------------------------------------------------------
-- 3. The three limits

module _ {L B : Set} (same? : Discrete L) (tree-of : L → Tree B) where
  open Shelves same? tree-of

  Within : Limits → Shelf → Set
  Within m S = (how-many S ≤ Limits.most m) × (all-keys S ≤ Limits.keys m) × (all-nodes S ≤ Limits.nodes m)

  -- The charge is the size: the nodes that the fuel can reach, and no fewer than there are keys.
  size-right : {x : Label} (f : Found x) → Found.its-size f ≡ reachable x
  size-right = Found.measured

  keys-few : {x : Label} (f : Found x) → size (key-list f) ≤ Found.its-size f
  keys-few {label l n δ} f = subst (λ ks → size ks ≤ Found.its-size f) (sym (Known-keys.all-keys (Found.its-keys f)))
    (subst (size (collected (trimmed n δ (tree-of l)) []) ≤_) (trans (+0 (visits n δ (tree-of l))) (sym (Found.measured f))) (few-keys n δ (tree-of l) []))

  -- A look costs the size, or all of the work, and never more than the work.
  look-cost : (x : Label) (w : Nat) → snd (look-for x w) ≤ w
  look-cost (label l n δ) w = by (survey w n δ (tree-of l) []) (survey-bought w n δ (tree-of l) [])
    where
    by : (r : Paid (Tree B × List ID)) (b : Bought r w _ (visits n δ (tree-of l))) → snd (read-off (label l n δ) w r b) ≤ w
    by (just (_ , left)) b = minus-≤ w left
    by nothing           b = ≤-refl w

  -- So a promise covers the nodes that will be found, and their keys.
  Covered : {x : Label} (w : Nat) → Maybe (Found x) × Nat → Set
  Covered w (just f , v)  = Found.its-size f ≤ w
  Covered w (nothing , v) = ⊤

  covered : (x : Label) (w : Nat) → Covered w (look-for x w)
  covered (label l n δ) w = by (survey w n δ (tree-of l) []) (survey-bought w n δ (tree-of l) [])
    where
    by : (r : Paid (Tree B × List ID)) (b : Bought r w _ (visits n δ (tree-of l))) → Covered w (read-off (label l n δ) w r b)
    by (just (_ , left)) b = minus-≤ w left
    by nothing           b = tt

  -- Trimming brings any shelf within.
  trim-within : (most k n : Nat) (S : Shelf) → Within (limits most k n) (trim most k n S)
  trim-within zero       k n S       = tt , tt , tt
  trim-within (suc most) k n []      = tt , tt , tt
  trim-within (suc most) k n (e ∷ S) = by (less-if-fits (keys-of e) k) (less-if-fits (nodes-of e) n) refl refl
    where
    by : (r s : Maybe Nat) → less-if-fits (keys-of e) k ≡ r → less-if-fits (nodes-of e) n ≡ s → Within (limits (suc most) k n) (keeping r s most k n e S)
    by (just k′) (just n′) p q with trim-within most k′ n′ S
    ... | a , b , c = a , subst (keys-of e + all-keys T ≤_) (left-over (keys-of e) k p) (beyond (keys-of e) (all-keys T) k′ b)
                        , subst (nodes-of e + all-nodes T ≤_) (left-over (nodes-of e) n q) (beyond (nodes-of e) (all-nodes T) n′ c)
      where T = trim most k′ n′ S
    by (just _)  nothing   p q = trim-within (suc most) k n S
    by nothing   _         p q = trim-within (suc most) k n S

  put-within : (m : Limits) (e : Entry) (S : Shelf) → Within m (put m e S)
  put-within (limits most k n) e S = trim-within most k n (e ∷ S)

  -- Taking a summary out and putting it in front changes no total.
  Moved : (Entry → Nat) → (x : Label) → Shelf → Maybe (Found x) × Shelf → Set
  Moved g x S (just f  , S′) = total g S ≡ g (kept x f) + total g S′
  Moved g x S (nothing , S′) = ⊤

  private
    further : (g : Entry → Nat) (x : Label) (e : Entry) (S : Shelf) (r : Maybe (Found x) × Shelf) → Moved g x S r → Moved g x (e ∷ S) (fst r , e ∷ snd r)
    further g x e S (just f , S′)  h = trans (cong (g e +_) h) (exchange (g e) (g (kept x f)) (total g S′))
    further g x e S (nothing , S′) _ = tt

  moved : (g : Entry → Nat) (x : Label) (S : Shelf) → Moved g x S (take-out x S)
  moved g x []             = tt
  moved g x (kept y f ∷ S) = by (same-label y x)
    where
    by : (d : Dec (y ≡ x)) → Moved g x (kept y f ∷ S) (this-one d f S)
    by (yes refl) = refl
    by (no _)     = further g x (kept y f) S (take-out x S) (moved g x S)
  moved g x (promised y w ∷ S) = by (same-label y x)
    where
    by : (d : Dec (y ≡ x)) → Moved g x (promised y w ∷ S) (this-promise d w S)
    by (yes _) = tt
    by (no _)  = further g x (promised y w) S (take-out x S) (moved g x S)

  in-front : (m : Limits) (x : Label) (S : Shelf) (f : Found x) (S′ : Shelf) → Within m S → ((g : Entry → Nat) → Moved g x S (just f , S′)) → Within m (kept x f ∷ S′)
  in-front m x S f S′ (a , b , c) h = subst (_≤ Limits.most m) (h λ _ → 1) a , subst (_≤ Limits.keys m) (h keys-of) b , subst (_≤ Limits.nodes m) (h nodes-of) c

  -- What was put there and fits is found by the next look: the repeat hit.
  put-found : (most k n : Nat) (x : Label) (f : Found x) (S : Shelf) → size (key-list f) ≤ k → Found.its-size f ≤ n
            → fst (take-out x (put (limits (suc most) k n) (kept x f) S)) ≡ just f
  put-found most k n x f S p q = by (less-if-fits (size (key-list f)) k) (less-if-fits (Found.its-size f) n) (fitting (size (key-list f)) k p) (fitting (Found.its-size f) n q)
    where
    fitting : (a b : Nat) → a ≤ b → Σ Nat λ z → less-if-fits a b ≡ just z
    fitting zero    b       p = b , refl
    fitting (suc a) zero    ()
    fitting (suc a) (suc b) p = fitting a b p
    found-first : (T : Shelf) → fst (take-out x (kept x f ∷ T)) ≡ just f
    found-first T = at (same-label x x)
      where
      at : (d : Dec (x ≡ x)) → fst (this-one d f T) ≡ just f
      at (yes e) = cong (λ e → fst (this-one (yes e) f T)) (unique same-label e refl)
      at (no h)  = ⊥-elim (h refl)
    by : (r s : Maybe Nat) → (Σ Nat λ z → r ≡ just z) → (Σ Nat λ z → s ≡ just z) → fst (take-out x (keeping r s most k n (kept x f) S)) ≡ just f
    by (just k′) (just n′) _ _ = found-first (trim most k′ n′ S)
    by nothing   _         (_ , ()) _
    by (just _)  nothing   _ (_ , ())

  -- What is too large for either limit is left out, and the shelf is trimmed as if it weren't there.
  too-large : (most k n : Nat) (e : Entry) (S : Shelf) → (suc k ≤ keys-of e) ⊎ (suc n ≤ nodes-of e) → put (limits (suc most) k n) e S ≡ trim (suc most) k n S
  too-large most k n e S p = by p
    where
    none : (a b : Nat) → suc b ≤ a → less-if-fits a b ≡ nothing
    none (suc a) zero    p = refl
    none (suc a) (suc b) p = none a b p
    second-none : (r : Maybe Nat) → keeping r nothing most k n e S ≡ trim (suc most) k n S
    second-none (just _) = refl
    second-none nothing  = refl
    by : (suc k ≤ keys-of e) ⊎ (suc n ≤ nodes-of e) → put (limits (suc most) k n) e S ≡ trim (suc most) k n S
    by (inl p) = cong (λ r → keeping r (less-if-fits (nodes-of e) n) most k n e S) (none (keys-of e) k p)
    by (inr p) = trans (cong (λ r → keeping (less-if-fits (keys-of e) k) r most k n e S) (none (nodes-of e) n p)) (second-none (less-if-fits (keys-of e) k))

  ----------------------------------------------------------------------
  -- Settling lets no total grow, and costs at most the nodes that were charged.

  private
    -- A number that gets no larger when a promise is kept
    Shrinks : (Entry → Nat) → Set
    Shrinks g = (x : Label) (w : Nat) (f : Found x) → Found.its-size f ≤ w → g (kept x f) ≤ g (promised x w)

    settled : (g : Entry → Nat) → Shrinks g → (S : Shelf) → total g (fst (settle S)) ≤ total g S
    settled g h []                 = tt
    settled g h (kept x f ∷ S)     = beyond (g (kept x f)) (total g (fst (settle S))) (total g S) (settled g h S)
    settled g h (promised x w ∷ S) = by (look-for x w) (covered x w)
      where
      T = fst (settle S)
      by : (b : Maybe (Found x) × Nat) → Covered w b → total g (fst (instead b (settle S))) ≤ g (promised x w) + total g S
      by (just f , v)  p = added (g (kept x f)) (g (promised x w)) (total g T) (total g S) (h x w f p) (settled g h S)
      by (nothing , v) p = ≤-trans (total g T) (total g S) (g (promised x w) + total g S) (settled g h S) (more (g (promised x w)) (total g S))

  settle-within : (m : Limits) (S : Shelf) → Within m S → Within m (fst (settle S))
  settle-within m S (a , b , c) =
      ≤-trans (how-many T) (how-many S) (Limits.most m) (settled (λ _ → 1) (λ _ _ _ _ → tt) S) a
    , ≤-trans (all-keys T) (all-keys S) (Limits.keys m) (settled keys-of (λ x w f → ≤-trans (size (key-list f)) (Found.its-size f) w (keys-few f)) S) b
    , ≤-trans (all-nodes T) (all-nodes S) (Limits.nodes m) (settled nodes-of (λ _ _ _ p → p) S) c
    where T = fst (settle S)

  settle-cost : (S : Shelf) → snd (settle S) ≤ all-nodes S
  settle-cost []                 = tt
  settle-cost (kept x f ∷ S)     = ≤-trans (snd (settle S)) (all-nodes S) (Found.its-size f + all-nodes S) (settle-cost S) (more (Found.its-size f) (all-nodes S))
  settle-cost (promised x w ∷ S) = by (look-for x w) (look-cost x w)
    where
    by : (b : Maybe (Found x) × Nat) → snd b ≤ w → snd (instead b (settle S)) ≤ w + all-nodes S
    by (just f , v)  q = added v w (snd (settle S)) (all-nodes S) q (settle-cost S)
    by (nothing , v) q = added v w (snd (settle S)) (all-nodes S) q (settle-cost S)

  ----------------------------------------------------------------------
  -- What stays is decided by the charged numbers. No tree is looked at for a promise.

  charged : Shelf → List (Nat × Nat)
  charged []      = []
  charged (e ∷ S) = (keys-of e , nodes-of e) ∷ charged S

  trim-numbers    : (most k n : Nat) → List (Nat × Nat) → List (Nat × Nat)
  keeping-numbers : Maybe Nat → Maybe Nat → (most k n : Nat) → Nat × Nat → List (Nat × Nat) → List (Nat × Nat)
  trim-numbers zero       k n ps       = []
  trim-numbers (suc most) k n []       = []
  trim-numbers (suc most) k n (p ∷ ps) = keeping-numbers (less-if-fits (fst p) k) (less-if-fits (snd p) n) most k n p ps
  keeping-numbers (just k′) (just n′) most k n p ps = p ∷ trim-numbers most k′ n′ ps
  keeping-numbers _         _         most k n p ps = trim-numbers (suc most) k n ps

  by-numbers : (most k n : Nat) (S : Shelf) → charged (trim most k n S) ≡ trim-numbers most k n (charged S)
  by-numbers zero       k n S       = refl
  by-numbers (suc most) k n []      = refl
  by-numbers (suc most) k n (e ∷ S) = by (less-if-fits (keys-of e) k) (less-if-fits (nodes-of e) n)
    where
    by : (r s : Maybe Nat) → charged (keeping r s most k n e S) ≡ keeping-numbers r s most k n (keys-of e , nodes-of e) (charged S)
    by (just k′) (just n′) = cong (_ ∷_) (by-numbers most k′ n′ S)
    by (just _)  nothing   = by-numbers (suc most) k n S
    by nothing   _         = by-numbers (suc most) k n S

  ----------------------------------------------------------------------
  -- The constructors of all kept trees, each tree counted in full

  in-memory : Shelf → Nat
  in-memory []                 = 0
  in-memory (kept x f ∷ S)     = constructors (Known-keys.part (Found.its-keys f)) + in-memory S
  in-memory (promised _ _ ∷ S) = in-memory S

  memory-bounded : (S : Shelf) → in-memory S ≤ how-many S + (all-nodes S + all-nodes S)
  memory-bounded []                 = tt
  memory-bounded (promised x w ∷ S) = ≤-trans (in-memory S) (h + (a + a)) (suc (h + ((w + a) + (w + a)))) (memory-bounded S)
    (≤-trans (h + (a + a)) (h + ((w + a) + (w + a))) (suc (h + ((w + a) + (w + a)))) (beyond h (a + a) ((w + a) + (w + a)) (added a (w + a) a (w + a) (more w a) (more w a))) (more 1 (h + ((w + a) + (w + a)))))
    where
    h = how-many S
    a = all-nodes S
  memory-bounded (kept x@(label l n δ) f ∷ S) = subst (constructors P + in-memory S ≤_) shuffled (added (constructors P) (suc (v + v)) (in-memory S) (how-many S + (a + a)) one-tree (memory-bounded S))
    where
    P = Known-keys.part (Found.its-keys f)
    v = Found.its-size f
    a = all-nodes S
    one-tree : constructors P ≤ suc (v + v)
    one-tree = subst (λ t → constructors t ≤ suc (v + v)) (sym (Known-keys.same-part (Found.its-keys f)))
      (subst (λ z → constructors (trimmed n δ (tree-of l)) ≤ suc (z + z)) (sym (Found.measured f)) (twice-and-one n δ (tree-of l)))
    shuffled : suc (v + v) + (how-many S + (a + a)) ≡ suc (how-many S + ((v + a) + (v + a)))
    shuffled = cong suc (trans (exchange (v + v) (how-many S) (a + a)) (cong (how-many S +_) (trans (+-assoc v v (a + a)) (trans (cong (v +_) (exchange v a a)) (sym (+-assoc v a (v + a)))))))

------------------------------------------------------------------------
-- 4. The calls and the settlings

module _ {L A B C : Set} (same? : Discrete L) (tree-of : L → Tree B) (go : Going A B C) (m : Limits) where
  open Calls same? tree-of go m

  -- What the product gives without any client
  ordinary : Client A B C → Call → Stream C
  ordinary W (call (label l n δ) _ _ _ t) = flat (over W n δ (pair t (tree-of l)))

  -- The visits that a call may make for keys before its first pair. A promise makes none.
  before-the-first : Prepare → Nat
  before-the-first (at-once w) = w
  before-the-first _           = 0

  record Fine (W : Client A B C) (c : Call) (r : Reply) : Set where
    constructor fine
    field
      same-results : only (Reply.stream r) ≡ ordinary W c
      own-limits   : Kept 0 (Call.places c) (Call.work c) (Reply.stream r)
      key-work     : Reply.prepared r ≤ before-the-first (Call.prepare c)

  module _ (W : Client A B C) (g : Gives go W) where

    private
      In : Shelf → Set
      In = Within same? tree-of m

      with-any : (c : Call) (f : Maybe (Found (Call.about c))) → (only (serve-with c f) ≡ ordinary W c) × Kept 0 (Call.places c) (Call.work c) (serve-with c f)
      with-any (call (label l n δ) places work _ t) (just f) = carried-right go places work n δ (tree-of l) (just (Found.its-keys f)) t W g , carried-kept go places work n δ (tree-of l) (just (Found.its-keys f)) t
      with-any (call (label l n δ) places work _ t) nothing  = carried-right go places work n δ (tree-of l) nothing t W g , carried-kept go places work n δ (tree-of l) nothing t

      missed-fine : (c : Call) (p : Prepare) → Call.prepare c ≡ p → (S S′ : Shelf) → In S → Fine W c (fst (missed c p S S′)) × In (snd (missed c p S S′))
      missed-fine c nothing-kept  e S S′ w = fine (fst (with-any c nothing)) (snd (with-any c nothing)) tt , w
      missed-fine c (for-later v) e S S′ w = fine (fst (with-any c nothing)) (snd (with-any c nothing)) tt , put-within same? tree-of m (promised (Call.about c) v) S′
      missed-fine c (at-once v)   e S S′ w = by (look-for (Call.about c) v) (subst (λ p → snd (look-for (Call.about c) v) ≤ before-the-first p) (sym e) (look-cost same? tree-of (Call.about c) v))
        where
        by : (b : Maybe (Found (Call.about c)) × Nat) → snd b ≤ before-the-first (Call.prepare c) → Fine W c (fst (bought c b S S′)) × In (snd (bought c b S S′))
        by (just f , _)  h = fine (fst (with-any c (just f))) (snd (with-any c (just f))) h , put-within same? tree-of m (kept (Call.about c) f) S′
        by (nothing , _) h = fine (fst (with-any c nothing)) (snd (with-any c nothing)) h , w

    one-call-fine : (c : Call) (S : Shelf) → In S → Fine W c (fst (one-call c S)) × In (snd (one-call c S))
    one-call-fine c S w = by (take-out x S) (λ g → moved same? tree-of g x S)
      where
      x = Call.about c
      by : (r : Maybe (Found x) × Shelf) → ((g : Entry → Nat) → Moved same? tree-of g x S r) → Fine W c (fst (served c r S)) × In (snd (served c r S))
      by (just f  , S′) h = fine (fst (with-any c (just f))) (snd (with-any c (just f))) tt , in-front same? tree-of m x S f S′ w h
      by (nothing , S′) h = missed-fine c (Call.prepare c) refl S S′ w

    -- A settling costs no more than all the nodes that the shelf may have.
    Step-fine : Step → Reply ⊎ Nat → Set
    Step-fine (a-call c) (inl r) = Fine W c r
    Step-fine settling   (inr v) = v ≤ Limits.nodes m
    Step-fine _          _       = ⊥

    All-fine : List Step → List ((Reply ⊎ Nat) × Shelf) → Set
    All-fine []       []             = ⊤
    All-fine (p ∷ ps) ((r , S) ∷ rs) = Step-fine p r × In S × All-fine ps rs
    All-fine _        _              = ⊥

    one-step-fine : (p : Step) (S : Shelf) → In S → Step-fine p (fst (one-step p S)) × In (snd (one-step p S))
    one-step-fine (a-call c) S w = one-call-fine c S w
    one-step-fine settling   S w = ≤-trans (snd (settle S)) (all-nodes S) (Limits.nodes m) (settle-cost same? tree-of S) (snd (snd w)) , settle-within same? tree-of m S w

    session-fine : (ps : List Step) (S : Shelf) → In S → All-fine ps (session ps S)
    session-fine []       S w = tt
    session-fine (p ∷ ps) S w = fst h , snd h , session-fine ps (snd (one-step p S)) (snd h)
      where h = one-step-fine p S w

    from-empty : (ps : List Step) → All-fine ps (session ps [])
    from-empty ps = session-fine ps [] (tt , tt , tt)

    -- The results of a call don't depend on what was on the shelf.
    any-shelf : (c : Call) (S S′ : Shelf) → In S → In S′ → only (Reply.stream (fst (one-call c S))) ≡ only (Reply.stream (fst (one-call c S′)))
    any-shelf c S S′ w w′ = trans (Fine.same-results (fst (one-call-fine c S w))) (sym (Fine.same-results (fst (one-call-fine c S′ w′))))
