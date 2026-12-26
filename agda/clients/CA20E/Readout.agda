{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20E, the main theorem: the weighted sum after the local bits are removed is the
-- length of the tagged readout before that. Only here completions are listed.
module CA20E.Readout where

open import Kics.Base
open import Kics.Bag using (each ; sym ; trans ; cong)
open import Kics.Runtime using (answers)
open import CA13H.Language using (Problem ; Val)
open import CA15B.Program using (none)
open import CA15B.Regions using (Path ; answer ; failure ; waiting ; paths)
open import CA15B.Link using (Keys ; Distinct ; agree-none)
open import CA15B.Count using (twice^)
open import CA15C.Finite using (size)
open import CA15D.Rows using (map ; read)
import CA15D.Answer
open import CA13H.Enumerate using (count ; listed)
open import CA18H.Lists using (_*_ ; total-same ; total-const ; size-each)
open import CA19C.Noted using (successes)
open import CA19C.Linked using (runtime-noted)
open import CA19D.Spec using (Search ; Tagged ; Leaf ; filtered ; expanded ; hidden-row)
open import CA19D.Hide using (Closed ; answered ; contradicted ; failed ; stopped ; entry ; narrow ; removed)
open import CA19D.Counts using (copies ; count-copies ; left-open)
open import CA19D.Whole using (tagged-rows ; closed-rows ; delivered ; whole ; hidden-rows ; removed-rows ; removed-narrow ; repeated)
open import CA19E.Factor using (listed-weight)
open import CA20E.Count

-- CA15C and CA13H each have a length.
counts : {n : Nat} (xs : List (Val n)) → size xs ≡ count xs
counts []       = refl
counts (_ ∷ xs) = cong suc (counts xs)

private
  variable
    A B : Set

  size-map : (f : A → B) (xs : List A) → size (map f xs) ≡ size xs
  size-map f []       = refl
  size-map f (_ ∷ xs) = cong suc (size-map f xs)

  closed-size : (n k : Nat) (e : Closed n k) → size (closed-rows n k e) ≡ rows-left e
  closed-size n k (answered σ (CA15D.Answer.answer m τ r)) = trans (size-map (σ ,_) _) (trans (size-map (read m _ r) (listed m τ)) (listed-weight m τ))
  closed-size n k (contradicted _) = refl
  closed-size n k (failed _)       = refl
  closed-size n k (stopped _ _ _)  = refl

  repeated-size : (n k o : Nat) (xs : List _) → size (each xs (repeated {n} {k} o)) ≡ size xs * twice^ o
  repeated-size n k o xs = trans (size-each xs (repeated {n} {k} o))
    (trans (total-same _ _ xs λ { (σ , v) _ → trans (size-map (σ ,_) (copies o v)) (trans (counts (copies o v)) (count-copies o v)) }) (total-const (twice^ o) xs))

-- The completions of one answer with its own bits still there, narrowed
rows-before : (n k : Nat) → Problem k → Found n k → List (Tagged n k)
rows-before n k cs z = tagged-rows n k (narrow n k cs (entry n k (as-path z)))

-- The factor is exact for each answer.
one-answer : (n k : Nat) (cs : Problem k) (z : Found n k) → size (rows-before n k cs z) ≡ completions n k cs z
one-answer n k cs z@(σ , (s , b)) = trans (sym (size-map (hidden-row {n} {k}) (rows-before n k cs z)))
  (trans (cong size (trans (sym (hidden-rows n k (narrow n k cs (entry n k p)))) (removed-rows n k cs p)))
    (trans (repeated-size n k (left-open b) (closed-rows n k (removed (narrow n k cs (entry n k p)))))
      (cong (_* own-factor z) (trans (closed-size n k (removed (narrow n k cs (entry n k p)))) (cong rows-left (removed-narrow n k cs p))))))
  where p = as-path z

-- For any list of answers, however alternatives were attached to them
any-answers : (n k : Nat) (cs : Problem k) (zs : List (Found n k)) → size (each zs (rows-before n k cs)) ≡ all-completions n k cs zs
any-answers n k cs zs = trans (size-each zs (rows-before n k cs)) (total-same _ _ zs λ z _ → one-answer n k cs z)

module _ (n k : Nat) (key : Keys n) (d : Distinct n key) (f : Nat) (cs : Problem k) (t : Search n k) where

  -- The tagged readout of the runtime's own answers
  readout-now : List (Tagged n k)
  readout-now = each (answers (runtime n k key f t)) (rows-before n k cs)

  -- The main theorem
  runtime-size : size readout-now ≡ delivered-now n k key f cs t
  runtime-size = any-answers n k cs (answers (runtime n k key f t))

  -- The readout is CA19D's, and that of the specification, which expands and then filters.
  -- Tags, order and multiplicity are included.
  readout-delivered : readout-now ≡ delivered n k f cs t
  readout-delivered = trans (cong (λ zs → each zs (rows-before n k cs)) (cong answers (runtime-noted n key d f [] (none n) (agree-none n key) t))) (sym (rows (paths n f (none n) t)))
    where
    rows : (ps : List (Path n (Leaf n k))) → each (map (narrow n k cs) (map (entry n k) ps)) (tagged-rows n k) ≡ each (successes ps) (rows-before n k cs)
    rows []                     = refl
    rows ((σ , answer a) ∷ ps)  = cong (rows-before n k cs (σ , a) ++_) (rows ps)
    rows ((σ , failure) ∷ ps)   = rows ps
    rows ((σ , waiting u) ∷ ps) = rows ps

  readout-specified : readout-now ≡ filtered n k cs (expanded n k f t)
  readout-specified = trans readout-delivered (whole n k f cs t)

  specified-size : size (filtered n k cs (expanded n k f t)) ≡ delivered-now n k key f cs t
  specified-size = trans (cong size (sym readout-specified)) runtime-size
