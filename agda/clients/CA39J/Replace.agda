{-# OPTIONS --safe --cubical-compatible #-}

module CA39J.Replace where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Agda.Builtin.Char using (Char)
open import CA36I.Layouts using (Layout)
open import CA38J.Lines
open import CA38J.LinesRight using (Inside; none; then-rest; all-back; Cut; cut-anywhere; cut-after)

Chars = List Char

assoc : {A : Set} (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
assoc [] ys zs = refl
assoc (x ∷ xs) ys zs = cong (x ∷_) (assoc xs ys zs)

module _ (l : Layout) where

  -- Parse only the public path. Malformed complete records block recovery.
  trim : Found → Maybe (Chars × Chars)
  trim (found ss (unfinished tail)) = just (printed-all l ss , tail)
  trim (found ss (malformed _)) = nothing

  recover : Chars → Maybe (Chars × Chars)
  recover raw = trim (read-all l raw)

  -- An interrupted append retains a prefix of the bytes written, here at
  -- character boundaries. The display alphabet used by the tests is ASCII.
  record Image (ss : List Said) (raw : Chars) : Set where
    constructor image
    field
      suffix : Chars
      outside : Inside suffix
      contents : raw ≡ printed-all l ss ++ suffix

  correct : (ss : List Said) (raw : Chars) (i : Image ss raw) →
    recover raw ≡ just (printed-all l ss , Image.suffix i)
  correct ss raw (image rest h e) = cong trim (trans (cong (read-all l) e) (then-rest l ss h))

  clean : (ss : List Said) → Image ss (printed-all l ss)
  clean ss = image [] none (right (printed-all l ss))
    where
    right : (xs : Chars) → xs ≡ xs ++ []
    right [] = refl
    right (x ∷ xs) = cong (x ∷_) (right xs)

  -- Staging uses a distinct file. Only a complete, file-synced copy can
  -- replace the path. Before directory sync either old or new can persist.
  data Phase : Set where
    writing : Chars → Phase
    flushed renamed-old renamed-new synced : Phase

  visible : (ss : List Said) → Chars → Phase → Chars
  visible ss raw (writing _) = raw
  visible ss raw flushed = raw
  visible ss raw renamed-old = raw
  visible ss raw renamed-new = printed-all l ss
  visible ss raw synced = printed-all l ss

  interrupted : (ss : List Said) (raw : Chars) → Image ss raw → (p : Phase) → Image ss (visible ss raw p)
  interrupted ss raw i (writing _) = i
  interrupted ss raw i flushed = i
  interrupted ss raw i renamed-old = i
  interrupted ss raw i renamed-new = clean ss
  interrupted ss raw i synced = clean ss

  -- Each restart ignores abandoned staging files and re-reads the path.
  retries : (ss : List Said) → Chars → List Phase → Chars
  retries ss raw [] = raw
  retries ss raw (p ∷ ps) = retries ss (visible ss raw p) ps

  invariant : (ss : List Said) (raw : Chars) → Image ss raw → (ps : List Phase) →
    Image ss (retries ss raw ps)
  invariant ss raw i [] = i
  invariant ss raw i (p ∷ ps) = invariant ss (visible ss raw p) (interrupted ss raw i p) ps

  restart : (ss : List Said) (raw : Chars) → Image ss raw → (ps : List Phase) →
    Σ Chars λ discarded → recover (retries ss raw ps) ≡ just (printed-all l ss , discarded)
  restart ss raw i ps = let j = invariant ss raw i ps in Image.suffix j , correct ss _ j

  concat : (ss ts : List Said) → printed-all l (ss ++ ts) ≡ printed-all l ss ++ printed-all l ts
  concat [] ts = refl
  concat (s ∷ ss) ts = trans (cong (λ xs → printed l s ++ '\n' ∷ xs) (concat ss ts))
    (sym (assoc (printed l s) ('\n' ∷ printed-all l ss) (printed-all l ts)))

  -- Next append starts only at the synced path. Even a cut during that
  -- append gives another Image, with precisely the complete new records.
  append-cut : (ss ts : List Said) (prefix lost : Chars) → printed-all l ts ≡ prefix ++ lost →
    Σ (List Said) λ added → Σ (List Said) λ remaining →
      (ts ≡ added ++ remaining) × Image (ss ++ added) (printed-all l ss ++ prefix)
  append-cut ss ts prefix lost e with cut-anywhere l ts prefix lost e
  ... | cut-after added remaining rest order chars no-line _ =
    added , remaining , order , image rest no-line
      (trans (cong (printed-all l ss ++_) chars)
        (trans (sym (assoc (printed-all l ss) (printed-all l added) rest))
               (cong (_++ rest) (sym (concat ss added)))))

  published : (ss ts : List Said) → read-all l (printed-all l ss ++ printed-all l ts) ≡
    found (ss ++ ts) (unfinished [])
  published ss ts = trans (cong (read-all l) (sym (concat ss ts))) (all-back l (ss ++ ts))

  -- Execute the visible part of an attempt from the actual parser result.
  -- An abandoned staging file is never an input to this function.
  attempt : Chars → Phase → Maybe (Chars × Chars) → Maybe Chars
  attempt raw p nothing = nothing
  attempt raw (writing _) (just _) = just raw
  attempt raw flushed (just _) = just raw
  attempt raw renamed-old (just _) = just raw
  attempt raw renamed-new (just (cs , _)) = just cs
  attempt raw synced (just (cs , _)) = just cs

  simulates : (ss : List Said) (raw : Chars) (i : Image ss raw) (p : Phase) →
    attempt raw p (recover raw) ≡ just (visible ss raw p)
  simulates ss raw i p rewrite correct ss raw i = go p
    where
    go : (q : Phase) → attempt raw q (just (printed-all l ss , Image.suffix i)) ≡ just (visible ss raw q)
    go (writing _) = refl
    go flushed = refl
    go renamed-old = refl
    go renamed-new = refl
    go synced = refl

  -- Resume from the parser's actual result after the last successful sync.
  resume : Chars → List Said → Maybe Chars
  resume raw ts with attempt raw synced (recover raw)
  ... | nothing = nothing
  ... | just prefix = just (prefix ++ printed-all l ts)

  after-retries : (ss : List Said) (raw : Chars) → Image ss raw → (ps : List Phase) (ts : List Said) →
    resume (retries ss raw ps) ts ≡ just (printed-all l (ss ++ ts))
  after-retries ss raw i ps ts rewrite simulates ss (retries ss raw ps) (invariant ss raw i ps) synced =
    cong just (sym (concat ss ts))
