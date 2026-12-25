{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA17E: what a reading of k places promises about the SOURCE program, with any store and any fuel. Each answer read
-- has a source derivation, two never share one, and it is the derivation that the whole stream has at that place. What is
-- known to be complete depends on the end:
--
--   nothing          no more than that
--   just exhausted   every derivation was read
--   just cut         every derivation was read whose price is within the fuel
--
-- This module reaches the search, and the reader doesn't need it.
module CA17E.Certified where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Meaning.Demand using (Val; _yields_)
open import CA10A.Answers
open import CA10J.Linked
open import CA10J.RightFirst using (left-first; left-follows)
open import CA11D.Maps
open import CA11D.Store using (reindex; reindex-back; carried-reads)
open import CA11E.Price using (price; paid; bought)
open import CA11J.Certified using (answers-of)
open import CA11J.Engines using (Store; Engine; search-by)
open import CA11J.Streams
open import CA11J.StreamsCertified
open import CA13A.Agreement using (final-decodes)
open import CA17E.Boundary

module Reading (s : Store) (p : Linked) (n k : Nat) where

  whole : Stream (Val (ty p))
  whole = stream-by s n (shape p)

  part : Taken (Val (ty p))
  part = take k whole

  Yields : Val (ty p) → Set
  Yields v = _yields_ {ty p} (source p) v

  private
    certificate : Answers {ty p} (source p) (decode whole)
    certificate = answers-of-stream s p n

    variable
      v : Val (ty p)

  ----------------------------------------------------------------------
  -- After any reading

  derived : v ∈ front part → Yields v
  derived m = founded certificate (place k whole m)

  derived-once : (m m′ : v ∈ front part) → derived m ≡ derived m′ → m ≡ m′
  derived-once m m′ e = place-once k whole m m′ (once certificate _ _ e)

  -- The same answer in the list of an engine with this fuel, and in any finished list of the same source.
  in-engine : (e : Engine) → v ∈ front part → v ∈ answers (search-by e n (shape p))
  in-engine e m = move (stream-to-engine s p n e) (place k whole m)

  in-engine-keeps : (e : Engine) (m : v ∈ front part) → founded (answers-of e p n) (in-engine e m) ≡ derived m
  in-engine-keeps e m = keeps (stream-to-engine s p n e) (place k whole m)

  in-finished : {r : Outcome (Val (ty p))} (a : Answers {ty p} (source p) r) → Exhausted (status r) → v ∈ front part → v ∈ answers r
  in-finished a y m = part-of certificate a y (place k whole m)

  in-finished-keeps : {r : Outcome (Val (ty p))} (a : Answers {ty p} (source p) r) (y : Exhausted (status r)) (m : v ∈ front part)
                    → founded a (in-finished a y m) ≡ derived m
  in-finished-keeps a y m = part-of-founded certificate a y (place k whole m)

  ----------------------------------------------------------------------
  -- Prices: what choices a derivation needs

  cost : Yields v → Nat
  cost {v} d = price [] (shape p) (to (link p v) d)

  private
    same : decode whole ≡ search n [] (shape p)
    same = holds s n (shape p)

    -- The derivation at a place, as the search itself finds it there.
    as-found : (x : v ∈ answers (decode whole)) → to (link p v) (founded certificate x) ≡ sound n [] (shape p) (reindex same x)
    as-found x = trans (cong (to (link p _)) (carried-reads same (left-first p n) x)) (left-follows p n (reindex same x))

  derived-paid : (m : v ∈ front part) → cost (derived m) ≤ n
  derived-paid m = subst (λ d → price [] (shape p) d ≤ n) (sym (as-found (place k whole m))) (paid n [] (shape p) (reindex same (place k whole m)))

  ----------------------------------------------------------------------
  -- After a reading that saw the end

  Read : Yields v → Set
  Read {v} d = Σ (v ∈ front part) λ m → derived m ≡ d

  module _ (q : Status) (end : ended part ≡ just q) where

    private
      back : (x : v ∈ answers (decode whole)) → v ∈ front part
      back x = there k whole x (reached k whole (fst (only-seen k whole q end)) x)

      place-back : (x : v ∈ answers (decode whole)) → place k whole (back x) ≡ x
      place-back x = place-there k whole x (reached k whole (fst (only-seen k whole q end)) x)

    -- Cut or not: whatever the fuel pays for was read.
    all-paid : (d : Yields v) → cost d ≤ n → Read d
    all-paid {v} d h =
      let x , e = bought n [] (shape p) (to (link p v) d) h
          y     = reindex (sym same) x
      in back y , trans (cong (founded certificate) (place-back y))
           (trans (sym (from-to (link p v) _))
             (trans (cong (from (link p v)) (trans (as-found y) (trans (cong (sound n [] (shape p)) (reindex-back same x)) e)))
                    (from-to (link p v) d)))

    -- EXACTLY what is needed for every derivation: that the fuel pays for each. A cut doesn't refute it, and doesn't show it.
    covers : ({v : Val (ty p)} (d : Yields v) → cost d ≤ n) → {v : Val (ty p)} (d : Yields v) → Read d
    covers h d = all-paid d (h d)

    covered : ({v : Val (ty p)} (d : Yields v) → Read d) → {v : Val (ty p)} (d : Yields v) → cost d ≤ n
    covered h d = let m , e = h d in subst (λ d → cost d ≤ n) e (derived-paid m)

  -- `exhausted` shows it: the answers read are the source's derivations, one to one, and the reader is `derived`.
  module _ (end : ended part ≡ just exhausted) where

    private
      finished : Exhausted (status (decode whole))
      finished = subst Exhausted (trans (sym (snd (only-seen k whole exhausted end))) (final-decodes whole)) tt

      back : v ∈ answers (decode whole) → v ∈ front part
      back x = there k whole x (reached k whole (fst (only-seen k whole exhausted end)) x)

    all-derived : v ∈ front part ≅ Yields v
    all-derived = iso derived (λ d → back (position certificate finished d))
      (λ m → derived-once _ _ (there-and-back (derived m)))
      there-and-back
      where
      there-and-back : (d : Yields v) → derived (back (position certificate finished d)) ≡ d
      there-and-back d = trans (cong (founded certificate) (place-there k whole _ _)) (position-founded certificate finished d)

    -- A value that wasn't read has no derivation.
    absent-from : (v : Val (ty p)) → (v ∈ front part → ⊥) → Yields v → ⊥
    absent-from v never d = never (from all-derived d)
