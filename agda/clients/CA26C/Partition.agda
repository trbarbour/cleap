{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26C: the nodes of the pruned search and those of its skipped subtrees are the nodes
-- of the reference, each once. So a quick question and settling from its report never visit a
-- node twice, and together at most what the ordinary search visits. They visit all of it if
-- no skipped subtree is covered by evidence and none is cut.
--
-- This is about any tree with hints, true or not, and any solver.
module CA26C.Partition where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run; Verdict)
open import CA13H.Language
open import CA15E.Prune hiding (settle; settle-one; finish)
open import CA15E.Sound using (Each; each-++; reference; owing) renaming (nodes to count; nodesC to countC)
open import CA20F.Judge
open import CA26C.Lists
open import CA26C.Visits

private
  cong₂ : {B C D : Set} (f : B → C → D) {x x′ : B} {y y′ : C} → x ≡ x′ → y ≡ y′ → f x y ≡ f x′ y′
  cong₂ f refl refl = refl

------------------------------------------------------------------------
-- 1. The reference visits as many nodes as CA15E counts, and no node twice.

module _ {A : Set} where

  as-counted  : (m : Nat) (δ : Decisions) (T : Tree A) → length (visited m δ T) ≡ count m δ T
  as-countedC : (d : Maybe Bool) (m : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → length (visitedC d m δ i l r) ≡ countC d m δ i l r
  as-counted m δ (ret _)        = refl
  as-counted m δ (choice i l r) = cong suc (as-countedC (decided i δ) m δ i l r)
  as-counted m δ fail           = refl
  as-countedC (just false) m       δ i l r = trans (length-map (false ∷_) (visited m δ l)) (as-counted m δ l)
  as-countedC (just true)  m       δ i l r = trans (length-map (true ∷_) (visited m δ r)) (as-counted m δ r)
  as-countedC nothing      zero    δ i l r = refl
  as-countedC nothing      (suc m) δ i l r = trans (length-++ (map (false ∷_) ls) (map (true ∷_) rs))
    (cong₂ _+_ (trans (length-map (false ∷_) ls) (as-counted m _ l)) (trans (length-map (true ∷_) rs) (as-counted m _ r)))
    where
    ls = visited m ((i , false) ∷ δ) l
    rs = visited m ((i , true) ∷ δ) r

private
  tail-of : Address → Address
  tail-of []      = []
  tail-of (_ ∷ a) = a

  below-same : (b : Bool) (a c : Address) → b ∷ a ≡ b ∷ c → a ≡ c
  below-same b a c e = cong tail-of e

  not-root : (b : Bool) (as : List Address) → Each (λ a → [] ≡ a → ⊥) (map (b ∷_) as)
  not-root b []       = tt
  not-root b (a ∷ as) = (λ ()) , not-root b as

  two-sides : (as bs : List Address) → Each (λ a → Each (λ b → a ≡ b → ⊥) (map (true ∷_) bs)) (map (false ∷_) as)
  two-sides []       bs = tt
  two-sides (a ∷ as) bs = other bs , two-sides as bs
    where
    other : (bs : List Address) → Each (λ b → false ∷ a ≡ b → ⊥) (map (true ∷_) bs)
    other []       = tt
    other (b ∷ bs) = (λ ()) , other bs

module _ {A : Set} where

  no-node-twice  : (m : Nat) (δ : Decisions) (T : Tree A) → Unique (visited m δ T)
  no-node-twiceC : (d : Maybe Bool) (m : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → Each (λ a → [] ≡ a → ⊥) (visitedC d m δ i l r) × Unique (visitedC d m δ i l r)
  no-node-twice m δ (ret _)        = tt , tt
  no-node-twice m δ (choice i l r) = no-node-twiceC (decided i δ) m δ i l r
  no-node-twice m δ fail           = tt , tt
  no-node-twiceC (just false) m       δ i l r = not-root false _ , unique-map (false ∷_) (below-same false) _ (no-node-twice m δ l)
  no-node-twiceC (just true)  m       δ i l r = not-root true _ , unique-map (true ∷_) (below-same true) _ (no-node-twice m δ r)
  no-node-twiceC nothing      zero    δ i l r = tt , tt
  no-node-twiceC nothing      (suc m) δ i l r = each-++ (map (false ∷_) ls) (not-root false ls) (not-root true rs)
    , unique-++ (map (false ∷_) ls) (map (true ∷_) rs) (unique-map (false ∷_) (below-same false) ls (no-node-twice m _ l))
        (unique-map (true ∷_) (below-same true) rs (no-node-twice m _ r)) (two-sides ls rs)
    where
    ls = visited m ((i , false) ∷ δ) l
    rs = visited m ((i , true) ∷ δ) r

------------------------------------------------------------------------
-- 2. The trace is that of the landed search: as many nodes, and the same skipped subtrees.

module _ (n : Nat) (key : Var n → ID) (k : Nat) {A : Set} where

  private
    P  = prune n key k {A}
    PC = pruneC n key k {A}
    EC = enterC n key k {A}

  record Follows-it (t : Trace n A) (R : Report n A) : Set where
    constructor follows
    field
      same-visits : length (nodes t) ≡ visits R
      same-skips  : map snd (skips t) ≡ skipped R
  open Follows-it public

  private
    lowered : (b : Bool) (us : List (Address × Skip n A)) → map snd (map (lower b) us) ≡ map snd us
    lowered b us = map-map snd (lower b) snd (λ _ → refl) us

    under-it : (b : Bool) {t : Trace n A} {R : Report n A} → Follows-it t R → Follows-it (below b t) R
    under-it b {t} (follows v s) = follows (trans (length-map (b ∷_) (nodes t)) v) (trans (lowered b (skips t)) s)

    side : {t s : Trace n A} {R Q : Report n A} → Follows-it t R → Follows-it s Q → Follows-it (both-of t s) (beside R Q)
    side {t} {s} (follows v w) (follows x y) = follows (trans (length-++ (nodes t) (nodes s)) (cong₂ _+_ v x)) (trans (map-++ snd (skips t) (skips s)) (cong₂ _++_ w y))

  trace-right  : (m : Nat) (δ : Decisions) (s : Known n) (h : Hinted n A) → Follows-it (trace n key k m δ s h) (P m δ s h)
  traceC-right : (d : Maybe Bool) (m : Nat) (δ : Decisions) (s : Known n) (i : ID) (l r : Hinted n A) → Follows-it (traceC n key k d m δ s i l r) (PC d m δ s i l r)
  traceE-right : (c : Checked n) (m : Nat) (δ : Decisions) (h : Hinted n A) → Follows-it (traceE n key k c m δ h) (EC c m δ h)
  trace-right m δ s (ret v)        = follows refl refl
  trace-right m δ s (choice i l r) = let follows v w = traceC-right (decided i δ) m δ s i l r in follows (cong suc v) w
  trace-right m δ s fail           = follows refl refl
  trace-right m δ s (under cs h)   = let follows v w = traceE-right (check n k s cs) m δ h in follows v w
  traceC-right (just false) m       δ s i l r = under-it false (trace-right m δ s l)
  traceC-right (just true)  m       δ s i l r = under-it true (trace-right m δ s r)
  traceC-right nothing      zero    δ s i l r = follows refl refl
  traceC-right nothing      (suc m) δ s i l r = side (under-it false (looked-at (looks n k (store s) (owed s ++ ls)) (traceE-right (check n k s ls) m ((i , false) ∷ δ) l)))
                                                     (under-it true  (looked-at (looks n k (store s) (owed s ++ rs)) (traceE-right (check n k s rs) m ((i , true) ∷ δ) r)))
    where
    ls = told n key k {A} i false
    rs = told n key k {A} i true
    looked-at : {t : Trace n A} {R : Report n A} (c : Nat) → Follows-it t R → Follows-it t (look-at c R)
    looked-at c (follows v w) = follows v w
  traceE-right refuted     m δ h = follows refl refl
  traceE-right (open-as s) m δ h = trace-right m δ s h

  ----------------------------------------------------------------------
  -- 3. The partition

  private
    within-lower : (b : Bool) (p : Address × Skip n A) → within (lower b p) ≡ map (b ∷_) (within p)
    within-lower b (a , u) = sym (map-map (b ∷_) (a ++_) ((b ∷ a) ++_) (λ _ → refl) (visited (fuel u) (decisions u) (erase (subtree u))))

    revisits-lower : (b : Bool) (us : List (Address × Skip n A)) → revisits (map (lower b) us) ≡ map (b ∷_) (revisits us)
    revisits-lower b []       = refl
    revisits-lower b (p ∷ us) = trans (cong₂ _++_ (within-lower b p) (revisits-lower b us)) (sym (map-++ (b ∷_) (within p) (revisits us)))

    revisits-++ : (us ws : List (Address × Skip n A)) → revisits (us ++ ws) ≡ revisits us ++ revisits ws
    revisits-++ []       ws = refl
    revisits-++ (p ∷ us) ws = trans (cong (within p ++_) (revisits-++ us ws)) (sym (++-assoc (within p) (revisits us) (revisits ws)))

  -- What a trace leaves to the reference
  whole : Trace n A → List Address
  whole t = nodes t ++ revisits (skips t)

  private
    whole-below : (b : Bool) (t : Trace n A) → whole (below b t) ≡ map (b ∷_) (whole t)
    whole-below b t = trans (cong (map (b ∷_) (nodes t) ++_) (revisits-lower b (skips t))) (sym (map-++ (b ∷_) (nodes t) (revisits (skips t))))

    lower-~ : (b : Bool) (t : Trace n A) {as : List Address} → whole t ~ as → whole (below b t) ~ map (b ∷_) as
    lower-~ b t p = equal-so (whole-below b t) then map-~ (b ∷_) p

    map-id : (as : List Address) → map ([] ++_) as ≡ as
    map-id []       = refl
    map-id (a ∷ as) = cong (a ∷_) (map-id as)

  partition  : (m : Nat) (δ : Decisions) (s : Known n) (h : Hinted n A) → whole (trace n key k m δ s h) ~ visited m δ (erase h)
  partitionC : (d : Maybe Bool) (m : Nat) (δ : Decisions) (s : Known n) (i : ID) (l r : Hinted n A) → whole (traceC n key k d m δ s i l r) ~ visitedC d m δ i (erase l) (erase r)
  partitionE : (c : Checked n) (m : Nat) (δ : Decisions) (h : Hinted n A) → whole (traceE n key k c m δ h) ~ visited m δ (erase h)
  partition m δ s (ret v)        = same _
  partition m δ s (choice i l r) = keep (partitionC (decided i δ) m δ s i l r)
  partition m δ s fail           = same _
  partition m δ s (under cs h)   = partitionE (check n k s cs) m δ h
  partitionC (just false) m       δ s i l r = lower-~ false (trace n key k m δ s l) (partition m δ s l)
  partitionC (just true)  m       δ s i l r = lower-~ true (trace n key k m δ s r) (partition m δ s r)
  partitionC nothing      zero    δ s i l r = done
  partitionC nothing      (suc m) δ s i l r = equal-so (cong ((nodes a ++ nodes b) ++_) (revisits-++ (skips a) (skips b)))
    then regroup (nodes a) (nodes b) (revisits (skips a)) (revisits (skips b))
    then beside-~ (lower-~ false ta (partitionE (check n k s (told n key k {A} i false)) m ((i , false) ∷ δ) l)) (lower-~ true tb (partitionE (check n k s (told n key k {A} i true)) m ((i , true) ∷ δ) r))
    where
    ta = traceE n key k (check n k s (told n key k {A} i false)) m ((i , false) ∷ δ) l
    tb = traceE n key k (check n k s (told n key k {A} i true)) m ((i , true) ∷ δ) r
    a = below false ta
    b = below true tb
  partitionE refuted     m δ h = equal-so (trans (++-nil _) (map-id _))
  partitionE (open-as s) m δ h = partition m δ s h

------------------------------------------------------------------------
-- 4. What settling reads of the skipped subtrees

module _ {n : Nat} {A : Set} where

  settling-some : (js : Priced) (ps : List (Address × Skip n A)) → settling js ps ⊆ revisits ps
  settling-some js []       = none
  settling-some js (p ∷ ps) = by (ends js (snd p))
    where
    cut-off : (w : Status) → unless-cut {n} {A} w (settling js ps) ⊆ revisits ps
    cut-off cut       = nothing-of _
    cut-off exhausted = settling-some js ps
    by : (b : Bool) → settling-one b js p ps ⊆ (within p ++ revisits ps)
    by true  = beside-⊆ (nothing-of (within p)) (settling-some js ps)
    by false = beside-⊆ (all-of (within p)) (cut-off (status (reference (snd p))))

  second-some : (js : Priced) (w : Status) (ps : List (Address × Skip n A)) → second js w ps ⊆ revisits ps
  second-some js cut       ps = nothing-of _
  second-some js exhausted ps = settling-some js ps

  -- All of them, if no evidence covers one and none is cut
  settling-all : (js : Priced) (ps : List (Address × Skip n A)) → Each (λ p → ends js (snd p) ≡ false) ps → owing (map snd ps) ≡ exhausted → settling js ps ≡ revisits ps
  settling-all js []       _       _ = refl
  settling-all js (p ∷ ps) (e , h) x = by (ends js (snd p)) e (status (reference (snd p))) x refl
    where
    by : (b : Bool) → b ≡ false → (w : Status) → both w (owing (map snd ps)) ≡ exhausted → status (reference (snd p)) ≡ w
       → settling-one b js p ps ≡ within p ++ revisits ps
    by true  () w         x y
    by false e  cut       () y
    by false e  exhausted x y = cong (within p ++_) (trans (cong (λ w → unless-cut {n} {A} w (settling js ps)) y) (settling-all js ps h x))

  -- Nothing, if the verdict is known
  settling-none : (js : Priced) (ps : List (Address × Skip n A)) → all-end js (map snd ps) ≡ true → settling js ps ≡ []
  settling-none js []       e = refl
  settling-none js (p ∷ ps) e = by (ends js (snd p)) e
    where
    by : (b : Bool) → (b && all-end js (map snd ps)) ≡ true → settling-one b js p ps ≡ []
    by true  e = settling-none js ps e
    by false ()

------------------------------------------------------------------------
-- 5. A search from the start, and its report

module Asked (n : Nat) (key : Var n → ID) (k m : Nat) {A : Set} (h : Hinted n A) (js : Priced) where

  private
    R = prune n key k m [] (nothing-known n) h
    t = trace n key k m [] (nothing-known n) h
    T = erase h
    it = trace-right n key k m [] (nothing-known n) h

  first-visits second-visits ordinary : List Address
  first-visits  = nodes t
  second-visits = second js (walked R) (skips t)
  ordinary      = visited m [] T

  -- The first question: the nodes of the report
  first-count : length first-visits ≡ visits R
  first-count = same-visits it

  private
    some-of-it : (first-visits ++ second-visits) ⊆ whole n key k t
    some-of-it = beside-⊆ (all-of (nodes t)) (second-some js (walked R) (skips t))

    all-of-it : whole n key k t ~ ordinary
    all-of-it = partition n key k m [] (nothing-known n) h

  -- No node is visited twice, by the two together, whatever the verdict is.
  never-twice : Unique (first-visits ++ second-visits)
  never-twice = unique-⊆ some-of-it (unique-~ (flip-~ all-of-it) (no-node-twice m [] T))

  -- So together they are at most the ordinary search.
  at-most-once : length first-visits + length second-visits ≤ count m [] T
  at-most-once = subst (_≤ count m [] T) (length-++ first-visits second-visits)
    (subst (length (first-visits ++ second-visits) ≤_) (trans (length-~ all-of-it) (as-counted m [] T)) (length-⊆ some-of-it))

  private
    skips-of : map snd (skips t) ≡ skipped R
    skips-of = same-skips it

  -- A verdict that is known needs no second search.
  known-needs-none : (s : Status) → judge js R ≡ it-is s → second-visits ≡ []
  known-needs-none s e = by (walked R) (all-end js (skipped R)) (trans (cong (all-end js) skips-of)) e
    where
    by : (w : Status) (b : Bool) → (all-end js (skipped R) ≡ true → all-end js (map snd (skips t)) ≡ true) → says {n} {A} w (all-end js (skipped R)) (why js) ≡ it-is s → second js w (skips t) ≡ []
    by cut       b f e = refl
    by exhausted b f e = settling-none js (skips t) (f (covered (all-end js (skipped R)) e))
      where
      covered : (b : Bool) → says {n} {A} exhausted b (why js) ≡ it-is s → b ≡ true
      covered true  _ = refl
      covered false ()

  -- And then every node of a skipped subtree is saved.
  saved : (s : Status) → judge js R ≡ it-is s → length (first-visits ++ second-visits) + length (revisits (skips t)) ≡ count m [] T
  saved s e = trans (cong (λ v → length (first-visits ++ v) + length (revisits (skips t))) (known-needs-none s e))
    (trans (cong (λ v → length v + length (revisits (skips t))) (++-nil first-visits))
    (trans (sym (length-++ first-visits (revisits (skips t)))) (trans (length-~ all-of-it) (as-counted m [] T))))

  -- An unknown verdict that settles as `exhausted`, with evidence for no skipped subtree: the
  -- two questions are a partition of the ordinary search.
  splits : walked R ≡ exhausted → Each (λ u → ends js u ≡ false) (skipped R) → owing (skipped R) ≡ exhausted → (first-visits ++ second-visits) ~ ordinary
  splits w e x = equal-so (cong (first-visits ++_) (trans (cong (λ w → second js w (skips t)) w)
    (settling-all js (skips t) (pull (skips t) (subst (Each (λ u → ends js u ≡ false)) (sym skips-of) e)) (trans (cong owing skips-of) x)))) then all-of-it
    where
    pull : (ps : List (Address × Skip n A)) → Each (λ u → ends js u ≡ false) (map snd ps) → Each (λ p → ends js (snd p) ≡ false) ps
    pull []       _       = tt
    pull (_ ∷ ps) (x , h) = x , pull ps h
