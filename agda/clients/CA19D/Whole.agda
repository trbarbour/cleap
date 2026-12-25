{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19D, the whole search. Each success of a lazy search brings an alternative with
-- its own number of local bits. The caller's conditions can come before the local bits are
-- hidden, after it, or after their unknowns are removed, and the entries are equal. The
-- rows are those of the specification.
module CA19D.Whole where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst; each)
open import CA13H.Language using (Val; Problem; _⇔_)
open import CA13H.Brute using (sift; passes-all)
open import CA15B.Program using (Bits; Partial; none)
open import CA15B.Regions using (Path; answer; failure; waiting; paths; resume)
open import CA15B.Count using (fill)
open import CA15D.Rows using (map; read)
open import CA15D.Answer using (Answer)
open import CA15D.Exact using (rest; Instance)
open import CA15D.Listed using (readout; readout?)
open import CA18C.Spec using (seen-under)
open import CA18C.Regions using (restrict; restrict-rest; on-top; translated; region; all-shown)
open import CA18C.Exact using (valuation; beside; top-part; region-listed; shown-read; restrict-lists; passes-all-top)
open import CA19D.Spec
open import CA19D.Hide
open import CA19D.Commute
open import CA19D.Counts

------------------------------------------------------------------------
-- 1. The order doesn't matter

-- Equal entries, for every entry, however it was made
hidden-narrow : (n k : Nat) (cs : Problem k) (e : Open n k) → hidden (narrow n k cs e) ≡ narrow-closed n k cs (hidden e)
hidden-narrow n k cs (contradicted σ)     = refl
hidden-narrow n k cs (failed σ)           = refl
hidden-narrow n k cs (stopped σ u owed)   = refl
hidden-narrow n k cs (answered σ (m , a)) = trans (by (restrict (lifted m (map (on-top n k) cs)) a)) (cong (answered? σ (λ a → a)) (hide-restrict m (map (on-top n k) cs) a))
  where
  by : (t : Maybe (Answer (m + (k + n)))) → hidden (answered? σ (m ,_) t) ≡ answered? σ (λ a → a) (map? (hide m) t)
  by nothing  = refl
  by (just x) = refl

-- With the unknowns removed: for the entries of a search
removed-narrow : (n k : Nat) (cs : Problem k) (p : Path n (Leaf n k)) → removed (narrow n k cs (entry n k p)) ≡ narrow-closed n k cs (removed (entry n k p))
removed-narrow n k cs (σ , failure)        = refl
removed-narrow n k cs (σ , waiting u)      = refl
removed-narrow n k cs (σ , answer (s , b)) = trans (left (extended b a)) (trans (cong (answered? σ (λ a → a)) (trans (removal-restrict b a ds) (cong (λ t → after t (restrict ds)) (sym (removal b a))))) (sym (right (extended b a))))
  where
  a  = translated n k σ s
  m  = locals b
  ds = map (on-top n k) cs
  out : Answer (m + (k + n)) → Answer (k + n)
  out x = drops m (hide m x)
  left : (t : Maybe (Answer (m + (k + n)))) → removed (narrow n k cs (answered? σ (m ,_) t)) ≡ answered? σ (λ a → a) (map? out (after t (restrict (lifted m ds))))
  left nothing  = refl
  left (just x) = by (restrict (lifted m ds) x)
    where
    by : (t : Maybe (Answer (m + (k + n)))) → removed (answered? σ (m ,_) t) ≡ answered? σ (λ a → a) (map? out t)
    by nothing  = refl
    by (just y) = refl
  right : (t : Maybe (Answer (m + (k + n)))) → narrow-closed n k cs (removed (answered? σ (m ,_) t)) ≡ answered? σ (λ a → a) (after (map? out t) (restrict ds))
  right nothing  = refl
  right (just x) = refl

------------------------------------------------------------------------
-- 2. The rows, against the specification

tagged-rows : (n k : Nat) → Open n k → List (Tagged n k)
tagged-rows n k (answered σ (m , a)) = map (λ θ → σ , (m , θ)) (readout a)
tagged-rows n k (contradicted σ)     = []
tagged-rows n k (failed σ)           = []
tagged-rows n k (stopped σ u owed)   = []

closed-rows : (n k : Nat) → Closed n k → List (Partial n × Val (k + n))
closed-rows n k (answered σ a)     = map (σ ,_) (readout a)
closed-rows n k (contradicted σ)   = []
closed-rows n k (failed σ)         = []
closed-rows n k (stopped σ u owed) = []

delivered : (n k f : Nat) → Problem k → Search n k → List (Tagged n k)
delivered n k f cs t = each (map (narrow n k cs) (account n k f (none n) t)) (tagged-rows n k)

private
  answered-rows : (n k : Nat) (σ : Partial n) (m : Nat) (t : Maybe (Answer (m + (k + n))))
                → tagged-rows n k (answered? σ (m ,_) t) ≡ map (λ θ → σ , (m , θ)) (readout? t)
  answered-rows n k σ m nothing  = refl
  answered-rows n k σ m (just x) = refl

entry-rows : (n k : Nat) (p : Path n (Leaf n k)) → tagged-rows n k (entry n k p) ≡ expand n k p
entry-rows n k (σ , failure)        = refl
entry-rows n k (σ , waiting u)      = refl
entry-rows n k (σ , answer (s , b)) = trans (answered-rows n k σ m (extended b a)) (trans (cong (map T) (trans (extended-lists b a) (trans (cong (λ xs → each xs (completions b)) seen-rows) (each-map _ (completions b) (fill n σ)))))
  (map-each T _ (fill n σ)))
  where
  a = translated n k σ s
  m = locals b
  T : Val (m + (k + n)) → Tagged n k
  T θ = σ , (m , θ)
  seen-rows : readout a ≡ map (λ ρ → beside n k (seen-under n k s ρ) (valuation n ρ)) (fill n σ)
  seen-rows = trans (cong (map (read n (k + n) (all-shown n k s))) (region-listed n σ)) (trans (map-map _ _ (fill n σ)) (map-cong _ _ (shown-read n k s) (fill n σ)))

narrowed-rows : (n k : Nat) (cs : Problem k) (e : Open n k) → tagged-rows n k (narrow n k cs e) ≡ filtered n k cs (tagged-rows n k e)
narrowed-rows n k cs (contradicted σ)     = refl
narrowed-rows n k cs (failed σ)           = refl
narrowed-rows n k cs (stopped σ u owed)   = refl
narrowed-rows n k cs (answered σ (m , a)) = trans (answered-rows n k σ m (restrict ds a)) (trans (cong (map (λ θ → σ , (m , θ))) (trans (restrict-lists ds a) (sift-cong _ _ same (readout a)))) (sym (sift-map _ _ (readout a))))
  where
  ds = lifted m (map (on-top n k) cs)
  same : (θ : Val (m + (k + n))) → passes-all (m + (k + n)) ds θ ≡ passes-all k cs (top-part n k (rest m (k + n) θ))
  same θ = trans (passes-lifted m (map (on-top n k) cs) θ) (passes-all-top n k cs (rest m (k + n) θ))

-- Tags, numbers of local bits, order and multiplicity included
whole : (n k f : Nat) (cs : Problem k) (t : Search n k) → delivered n k f cs t ≡ filtered n k cs (expanded n k f t)
whole n k f cs t = trans (each-map (narrow n k cs) (tagged-rows n k) (account n k f (none n) t)) (trans (each-map (entry n k) _ ps)
  (trans (each-cong _ _ (λ e → trans (narrowed-rows n k cs (entry n k e)) (cong (filtered n k cs) (entry-rows n k e))) ps) (sym (sift-each _ (expand n k) ps))))
  where ps = paths n f (none n) t

-- Hiding forgets the local bits of each row, and no row.
hidden-rows : (n k : Nat) (e : Open n k) → closed-rows n k (hidden e) ≡ map (hidden-row {n} {k}) (tagged-rows n k e)
hidden-rows n k (contradicted σ)     = refl
hidden-rows n k (failed σ)           = refl
hidden-rows n k (stopped σ u owed)   = refl
hidden-rows n k (answered σ (m , a)) = trans (cong (map (σ ,_)) (hide-lists m a)) (trans (map-map _ _ (readout a)) (sym (map-map _ _ (readout a))))

-- Removing the unknowns divides by a factor that belongs to the entry.
repeated : {n k : Nat} → Nat → Partial n × Val (k + n) → List (Partial n × Val (k + n))
repeated o (σ , v) = map (σ ,_) (copies o v)

factor : {n k : Nat} → Path n (Leaf n k) → Nat
factor (σ , answer (s , b)) = left-open b
factor (σ , failure)        = 0
factor (σ , waiting u)      = 0

removed-rows : (n k : Nat) (cs : Problem k) (p : Path n (Leaf n k))
             → closed-rows n k (hidden (narrow n k cs (entry n k p))) ≡ each (closed-rows n k (removed (narrow n k cs (entry n k p)))) (repeated (factor p))
removed-rows n k cs (σ , failure)          = refl
removed-rows n k cs (σ , waiting u)        = refl
removed-rows n k cs p@(σ , answer (s , b)) =
  trans (cong (closed-rows n k) (hidden-narrow n k cs (entry n k p))) (trans (rows-of (λ m x → hide m x) (extended b a))
    (trans (cong (map (σ ,_)) (trans (factor-stays b a ds) (cong (λ t → each (readout? (after t (restrict ds))) (copies (left-open b))) (sym (removal b a)))))
      (trans (map-each (σ ,_) (copies (left-open b)) left) (trans (sym (each-map (σ ,_) (repeated (left-open b)) left))
        (cong (λ xs → each xs (repeated (left-open b))) (sym (trans (cong (closed-rows n k) (removed-narrow n k cs p)) (rows-of (λ m x → drops m (hide m x)) (extended b a)))))))))
  where
  a  = translated n k σ s
  m  = locals b
  ds = map (on-top n k) cs
  left = readout? (after (map? (λ x → drops m (hide m x)) (extended b a)) (restrict ds))
  rows-of : (h : (m : Nat) → Answer (m + (k + n)) → Answer (k + n)) (t : Maybe (Answer (m + (k + n))))
          → closed-rows n k (narrow-closed n k cs (close h (answered? σ (m ,_) t))) ≡ map (σ ,_) (readout? (after (map? (h m) t) (restrict ds)))
  rows-of h nothing  = refl
  rows-of h (just x) = by (restrict ds (h m x))
    where
    by : (t : Maybe (Answer (k + n))) → closed-rows n k (answered? σ (λ a → a) t) ≡ map (σ ,_) (readout? t)
    by nothing  = refl
    by (just y) = refl
