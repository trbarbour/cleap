{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10A, the provider's side. A provider has derivations `D` of its own, such as
-- those in a tree. Nothing is asked about how it ran, so an equation like CA8's
-- `this-run` isn't needed, and `D` may be anything that the source corresponds to.
module CA10A.Provider where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime using (Outcome; answers; status; Exhausted)
open import Meaning.Demand using (Ty; Exp; ∅; Val; _yields_)
open import CA10A.Answers

module _ {τ : Ty} {e : Exp ∅ τ} {r : Outcome (Val τ)} {D : Val τ → Set} where

  -- CA8's `Translation e t` is the first premise at `D = Derivation [] t`.
  introduce : (translation : (v : Val τ) → _yields_ {τ} e v ≅ D v)
            → (read : {v : Val τ} → v ∈ answers r → D v)
            → (distinct : {v : Val τ} (m m′ : v ∈ answers r) → read m ≡ read m′ → m ≡ m′)
            → (exact : Exhausted (status r) → {v : Val τ} → v ∈ answers r ≅ D v)
            → (same-map : (x : Exhausted (status r)) {v : Val τ} (m : v ∈ answers r) → to (exact x) m ≡ read m)
            → Answers {τ} e r
  introduce translation read distinct exact same-map = record
    { founded = λ {v} m → from (translation v) (read m)
    ; once    = λ {v} m m′ p → distinct m m′
        (trans (sym (to-from (translation v) (read m))) (trans (cong (to (translation v)) p) (to-from (translation v) (read m′))))
    ; all     = λ x {v} → iso (λ m → from (translation v) (to (exact x) m)) (λ d → from (exact x) (to (translation v) d))
        (λ m → trans (cong (from (exact x)) (to-from (translation v) _)) (from-to (exact x) m))
        (λ d → trans (cong (from (translation v)) (to-from (exact x) _)) (from-to (translation v) d))
    ; agrees  = λ x {v} m → cong (from (translation v)) (same-map x m)
    }

  -- The bijection need not be given whole. For an injective reader a lookup that it
  -- undoes is enough: the other law follows, and so does `same-map`.
  introduce-lookup : (translation : (v : Val τ) → _yields_ {τ} e v ≅ D v)
                   → (read : {v : Val τ} → v ∈ answers r → D v)
                   → (distinct : {v : Val τ} (m m′ : v ∈ answers r) → read m ≡ read m′ → m ≡ m′)
                   → (lookup : Exhausted (status r) → {v : Val τ} → D v → v ∈ answers r)
                   → (found : (x : Exhausted (status r)) {v : Val τ} (d : D v) → read (lookup x d) ≡ d)
                   → Answers {τ} e r
  introduce-lookup translation read distinct lookup found = introduce translation read distinct
    (λ x → iso read (lookup x) (λ m → distinct _ m (found x (read m))) (found x)) (λ _ _ → refl)

  -- The separate law. It names the provider's own reader and the translation, and says
  -- that the certificate reads each position as that provider did. It isn't a field of
  -- `Answers`, since a client would then have to know `D`.
  Follows : Answers {τ} e r → ((v : Val τ) → _yields_ {τ} e v ≅ D v) → ({v : Val τ} → v ∈ answers r → D v) → Set
  Follows a translation read = {v : Val τ} (m : v ∈ answers r) → to (translation v) (founded a m) ≡ read m

  introduce-follows : (translation : (v : Val τ) → _yields_ {τ} e v ≅ D v)
                    → (read : {v : Val τ} → v ∈ answers r → D v)
                    → (distinct : {v : Val τ} (m m′ : v ∈ answers r) → read m ≡ read m′ → m ≡ m′)
                    → (exact : Exhausted (status r) → {v : Val τ} → v ∈ answers r ≅ D v)
                    → (same-map : (x : Exhausted (status r)) {v : Val τ} (m : v ∈ answers r) → to (exact x) m ≡ read m)
                    → Follows (introduce translation read distinct exact same-map) translation read
  introduce-follows translation read _ _ _ {v} m = to-from (translation v) (read m)

  -- It leaves one reader, so with CA10A.Answers.same-reader one lookup too.
  follows-unique : (a b : Answers {τ} e r) (translation : (v : Val τ) → _yields_ {τ} e v ≅ D v) (read : {v : Val τ} → v ∈ answers r → D v)
                 → Follows a translation read → Follows b translation read
                 → {v : Val τ} (m : v ∈ answers r) → founded a m ≡ founded b m
  follows-unique a b translation read p q {v} m =
    trans (sym (from-to (translation v) _)) (trans (cong (from (translation v)) (trans (p m) (sym (q m)))) (from-to (translation v) _))
