{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10B: the right-first run and the source program. Every fact holds for any
-- `Translation`, so for any source expression whose tree is known to be right, and
-- each is exported under its own name for a later adapter. None goes through
-- `Certificate`, whose field `this-run` is about the left-first search.
module CA10B.Link where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Link.Statement using (SameBag)
open import Meaning.Demand using (Ty; Exp; ∅; Val; _yields_)
open import Meaning.Answers using (results; results≅)
open import Search.Certificate using (Translation; Certificate; certificate; source; complete)
open import CA10B.Provider
open import CA10B.Reader
open import CA10B.Mirror

module _ {τ : Ty} {e : Exp ∅ τ} {t : Tree (Val τ)} (s : Translation {τ} e t) (n : Nat) where

  runᴿ : Outcome (Val τ)
  runᴿ = searchᴿ n [] t

  -- The reader: the source derivation behind a position, for every run.
  foundᴿ : {v : Val τ} → v ∈ answers runᴿ → _yields_ {τ} e v
  foundᴿ {v} m = from (s v) (readᴿ n [] t m)

  -- Two positions never have the same one, also after a cut.
  onceᴿ : {v : Val τ} (m m′ : v ∈ answers runᴿ) → foundᴿ m ≡ foundᴿ m′ → m ≡ m′
  onceᴿ {v} m m′ p = read-onceᴿ n [] t m m′
    (trans (sym (to-from (s v) _)) (trans (cong (to (s v)) p) (to-from (s v) _)))

  -- An exhausted run has all of them, each once, and the map there is the reader.
  allᴿ : Exhausted (status runᴿ) → {v : Val τ} → v ∈ answers runᴿ ≅ _yields_ {τ} e v
  allᴿ x {v} = exactᴿ n [] t x ∘≅ flip≅ (s v)

  agreesᴿ : (x : Exhausted (status runᴿ)) {v : Val τ} (m : v ∈ answers runᴿ) → to (allᴿ x) m ≡ foundᴿ m
  agreesᴿ x {v} m = cong (from (s v)) (exact-readᴿ n [] t x m)

  -- The provider finishes with the fuel with which the left-first search does.
  finishesᴿ : Exhausted (status (search n [] t)) → Exhausted (status runᴿ)
  finishesᴿ = subst Exhausted (sym (same-status n [] t))

  enoughᴿ : height t ≤ n → Exhausted (status runᴿ)
  enoughᴿ h = finishesᴿ (exhausts n [] t h)

  -- The position that `mirror` gives has the source derivation that CA8's
  -- certificate gives for the original one, also after a cut.
  same-sourceᴿ : {v : Val τ} (m : v ∈ answers (search n [] t))
               → foundᴿ (to (mirror n [] t) m) ≡ source (certificate t s n) m
  same-sourceᴿ {v} m = cong (from (s v)) (same-label n [] t m)

  -- So a position that isn't the mirror image stands for another derivation.
  other-sourceᴿ : {v : Val τ} (m : v ∈ answers (search n [] t)) (m′ : v ∈ answers runᴿ) → (to (mirror n [] t) m ≡ m′ → ⊥)
                → foundᴿ m′ ≡ source (certificate t s n) m → ⊥
  other-sourceᴿ m m′ d p = d (onceᴿ _ _ (trans (same-sourceᴿ m) (sym p)))

  -- After exhaustion: the same bag as the source's own list of results,
  bag-of-source : Exhausted (status runᴿ) → SameBag (answers runᴿ) (results {τ} e)
  bag-of-source x v = allᴿ x ∘≅ flip≅ (results≅ e v)

  -- and as any other finished run with a certificate for the same source, whatever
  -- its tree and its fuel. The correspondence keeps the source derivation.
  bag-of-ca8 : {t′ : Tree (Val τ)} {k : Nat} {r : Outcome (Val τ)} → Certificate {τ} e t′ k r
             → Exhausted (status runᴿ) → Exhausted (status r) → SameBag (answers runᴿ) (answers r)
  bag-of-ca8 c x y v = allᴿ x ∘≅ flip≅ (complete c y)

  bag-keeps-source : {t′ : Tree (Val τ)} {k : Nat} {r : Outcome (Val τ)} (c : Certificate {τ} e t′ k r)
                   → (x : Exhausted (status runᴿ)) (y : Exhausted (status r)) {v : Val τ} (m : v ∈ answers runᴿ)
                   → to (complete c y) (to (bag-of-ca8 c x y v) m) ≡ foundᴿ m
  bag-keeps-source c x y m = trans (to-from (complete c y) _) (agreesᴿ x m)
