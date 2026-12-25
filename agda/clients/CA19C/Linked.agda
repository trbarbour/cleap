{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19C, the link: CA18C's narrowable answers, for the list that the runtime's
-- search returns. The keys of the bits must be distinct (CA15B), and nothing is asked of
-- the program, the fuel or the conditions.
module CA19C.Linked where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; each)
open import Kics.Runtime using (Decisions; search; Outcome; outcome; answers; status; Status)
open import CA13H.Language using (Problem)
open import CA13H.Brute using (sift; passes-all) renaming (put to choose)
open import CA15B.Program using (Var; Lazy; leaf; dead; read; Partial; none; known; put)
open import CA15B.Regions using (Path; answer; failure; waiting; paths; pathsC; put-same)
open import CA15B.Link using (Keys; Distinct; tree; Agree; agree-none; result; states; reported; searched)
open import CA15D.Rows using (map)
open import CA18C.Spec
open import CA18C.Regions
open import CA18C.Whole using (tagged-rows; narrowed-rows; entry-rows; delivered; narrow-twice; whole)
open import CA19C.Noted

private variable
  A B : Set

private
  map-++ : (f : A → B) (xs ys : List A) → map f (xs ++ ys) ≡ map f xs ++ map f ys
  map-++ f []       ys = refl
  map-++ f (x ∷ xs) ys = cong (f x ∷_) (map-++ f xs ys)

  _++≡_ : {xs xs′ ys ys′ : List A} → xs ≡ xs′ → ys ≡ ys′ → xs ++ ys ≡ xs′ ++ ys′
  refl ++≡ refl = refl

  outcome≡ : {xs ys : List A} {p q : Status} → xs ≡ ys → p ≡ q → outcome xs p ≡ outcome ys q
  outcome≡ refl refl = refl

  sift-++ : (P : A → Bool) (xs ys : List A) → sift P (xs ++ ys) ≡ sift P xs ++ sift P ys
  sift-++ P []       ys = refl
  sift-++ P (x ∷ xs) ys = trans (cong (choose (P x) x) (sift-++ P xs ys)) (by (P x))
    where
    by : (b : Bool) → choose b x (sift P xs ++ sift P ys) ≡ choose b x (sift P xs) ++ sift P ys
    by true  = refl
    by false = refl

------------------------------------------------------------------------
-- The regions belong to the runtime's answers, position by position

values : {n : Nat} (ps : List (Path n A)) → each ps result ≡ map snd (successes ps)
values []                     = refl
values ((σ , answer a) ∷ ps)  = cong (a ∷_) (values ps)
values ((σ , failure) ∷ ps)   = values ps
values ((σ , waiting _) ∷ ps) = values ps

attach-both : {R : Set} (zs : List (R × A)) → attach (map fst zs) (map snd zs) ≡ zs
attach-both []       = refl
attach-both (z ∷ zs) = cong (z ∷_) (attach-both zs)

-- The noted program follows the same paths. `σ` is what the search has decided already.
note : {n : Nat} → Path n A → Path n (Success n A)
note {n = n} (σ , answer a)  = σ , answer (σ , a)
note {n = n} (σ , failure)   = σ , failure
note {n = n} (σ , waiting u) = σ , waiting (noted n σ u)

paths-noted  : (n f : Nat) (σ : Partial n) (t : Lazy n A) → paths n f σ (noted n σ t) ≡ map note (paths n f σ t)
paths-notedC : (m : Maybe Bool) (n f : Nat) (σ : Partial n) (i : Var n) (l r : Lazy n A) → known n i σ ≡ m
             → pathsC m n f σ i (noted n (put n i false σ) l) (noted n (put n i true σ) r) ≡ map note (pathsC m n f σ i l r)
paths-noted n f σ (leaf a)     = refl
paths-noted n f σ dead         = refl
paths-noted n f σ (read i l r) = paths-notedC (known n i σ) n f σ i l r refl
paths-notedC (just false) n f       σ i l r e = trans (cong (λ τ → paths n f σ (noted n τ l)) (put-same n σ i e)) (paths-noted n f σ l)
paths-notedC (just true)  n f       σ i l r e = trans (cong (λ τ → paths n f σ (noted n τ r)) (put-same n σ i e)) (paths-noted n f σ r)
paths-notedC nothing      n zero    σ i l r e = refl
paths-notedC nothing      n (suc f) σ i l r e = trans (paths-noted n f _ l ++≡ paths-noted n f _ r) (sym (map-++ note (paths n f (put n i false σ) l) _))

reported-noted : {n : Nat} (ps : List (Path n A)) → reported (map note ps) ≡ outcome (successes ps) (states ps)
reported-noted ps = outcome≡ (results ps) (same-states ps)
  where
  results : (ps : List (Path _ _)) → each (map note ps) result ≡ successes ps
  results []                     = refl
  results ((σ , answer a) ∷ ps)  = cong ((σ , a) ∷_) (results ps)
  results ((σ , failure) ∷ ps)   = results ps
  results ((σ , waiting _) ∷ ps) = results ps
  same-states : (ps : List (Path _ _)) → states (map note ps) ≡ states ps
  same-states []                     = refl
  same-states ((σ , answer a) ∷ ps)  = same-states ps
  same-states ((σ , failure) ∷ ps)   = same-states ps
  same-states ((σ , waiting _) ∷ ps) = refl

module _ (n : Nat) (key : Keys n) (d : Distinct n key) (f : Nat) (δ : Decisions) (σ : Partial n) (a : Agree n key δ σ) (t : Lazy n A) where

  runtime-values : answers (search f δ (tree n key t)) ≡ map snd (successes (paths n f σ t))
  runtime-values = trans (cong answers (searched n key d f δ σ a t)) (values (paths n f σ t))

  attached : attach (regions n f σ t) (answers (search f δ (tree n key t))) ≡ successes (paths n f σ t)
  attached = trans (cong (attach (regions n f σ t)) runtime-values) (attach-both (successes (paths n f σ t)))

  -- The actual search of the noted program returns the successes, values and regions, and the status.
  runtime-noted : search f δ (tree n key (noted n σ t)) ≡ outcome (successes (paths n f σ t)) (states (paths n f σ t))
  runtime-noted = trans (searched n key d f δ σ a (noted n σ t)) (trans (cong reported (paths-noted n f σ t)) (reported-noted (paths n f σ t)))

  -- To note the regions changes no value, no order and no status.
  same-answers : map snd (answers (search f δ (tree n key (noted n σ t)))) ≡ answers (search f δ (tree n key t))
  same-answers = trans (cong (λ o → map snd (answers o)) runtime-noted) (sym runtime-values)

  same-status : status (search f δ (tree n key (noted n σ t))) ≡ status (search f δ (tree n key t))
  same-status = trans (cong status runtime-noted) (sym (cong status (searched n key d f δ σ a t)))

------------------------------------------------------------------------
-- Narrowing and expanding agree, for any list of successes

one-way : (n k : Nat) (cs : Problem k) (zs : List (Success n (Shown n k))) → narrow-then-read n k cs zs ≡ expand-then-filter n k cs zs
one-way n k cs []             = refl
one-way n k cs ((σ , s) ∷ zs) = trans
  (trans (narrowed-rows n k cs (answered σ (translated n k σ s))) (cong (filtered n k cs) (entry-rows n k (σ , answer s))) ++≡ one-way n k cs zs)
  (sym (sift-++ (λ e → passes-all k cs (visible {n} e)) (rows-of n k (σ , s)) (each zs (rows-of n k))))

-- Conditions that come one after another
then-more : (n k : Nat) (cs ds : Problem k) (zs : List (Success n (Shown n k))) → map (narrow n k ds) (narrowed n k cs zs) ≡ narrowed n k (cs ++ ds) zs
then-more n k cs ds []       = refl
then-more n k cs ds (z ∷ zs) = trans (cong (_∷ map (narrow n k ds) (narrowed n k cs zs)) (narrow-twice n k cs ds (success-entry n k z))) (cong (narrow n k (cs ++ ds) (success-entry n k z) ∷_) (then-more n k cs ds zs))

-- The rest of CA18C's account, failures and stopped paths, has no rows.
rows-of-account : (n k : Nat) (cs : Problem k) (ps : List (Path n (Shown n k)))
                → each (map (narrow n k cs) (map (entry n k) ps)) (tagged-rows n k) ≡ narrow-then-read n k cs (successes ps)
rows-of-account n k cs []                     = refl
rows-of-account n k cs ((σ , answer s) ∷ ps)  = cong (tagged-rows n k (narrow n k cs (answered σ (translated n k σ s))) ++_) (rows-of-account n k cs ps)
rows-of-account n k cs ((σ , failure) ∷ ps)   = rows-of-account n k cs ps
rows-of-account n k cs ((σ , waiting u) ∷ ps) = rows-of-account n k cs ps

------------------------------------------------------------------------
-- The main theorem, for the runtime's search from its start

module _ (n k : Nat) (key : Keys n) (d : Distinct n key) (f : Nat) (cs : Problem k) (t : Search n k) where

  private
    found : List (Shown n k)
    found = answers (search f [] (tree n key t))
    found-noted : List (Success n (Shown n k))
    found-noted = answers (search f [] (tree n key (noted n (none n) t)))
    a = agree-none n key

  -- With the regions beside the answers
  with-regions : (narrow-then-read n k cs (attach (regions n f (none n) t) found) ≡ expand-then-filter n k cs (attach (regions n f (none n) t) found))
               × (narrow-then-read n k cs (attach (regions n f (none n) t) found) ≡ delivered n k f cs t)
  with-regions = one-way n k cs (attach (regions n f (none n) t) found) , trans (cong (narrow-then-read n k cs) (attached n key d f [] (none n) a t)) (sym (rows-of-account n k cs (paths n f (none n) t)))

  -- With the answers of the noted program, and nothing else
  from-runtime : (narrow-then-read n k cs found-noted ≡ expand-then-filter n k cs found-noted)
               × (narrow-then-read n k cs found-noted ≡ delivered n k f cs t)
  from-runtime = one-way n k cs found-noted , trans (cong (narrow-then-read n k cs) (cong answers (runtime-noted n key d f [] (none n) a t))) (sym (rows-of-account n k cs (paths n f (none n) t)))

  -- CA18C's specification, which knows no runtime
  as-specified : narrow-then-read n k cs found-noted ≡ filtered n k cs (expanded n k f t)
  as-specified = trans (snd from-runtime) (whole n k f cs t)
