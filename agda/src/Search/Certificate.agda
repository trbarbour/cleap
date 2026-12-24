{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA8: what one bounded search tells a client about the source program. The
-- list, the status and the evidence belong to ONE result, which the type ties to
-- `search n [] t`: nothing is run again, and no other fuel is used.
--
--   S  `e yields v`                the derivations of `v` in the source
--   D  `Derivation [] t v`         those in the tree that is searched
--   M  `v ∈ answers result`        the positions of `v` in the returned list
--
-- S ≅ D holds for every run, and M → D too. M ≅ D needs exhaustion.
module Search.Certificate where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Link.Statement using (flip≅)
open import Link.Correct using (value-eq)
open import Meaning.Demand using (Ty; Exp; ∅; Val; _yields_)
open import Search.Positions

Translation : {τ : Ty} → Exp ∅ τ → Tree (Val τ) → Set
Translation {τ} e t = (v : Val τ) → (_yields_ {τ} e v) ≅ Derivation [] t v

record Certificate {τ : Ty} (e : Exp ∅ τ) (t : Tree (Val τ)) (n : Nat) (result : Outcome (Val τ)) : Set where
  field
    this-run    : result ≡ search n [] t
    translation : Translation {τ} e t
    soundness   : {v : Val τ} → v ∈ answers result → Derivation [] t v
    -- Also after a cut, two positions never have the same derivation.
    distinct    : {v : Val τ} (m m′ : v ∈ answers result) → soundness m ≡ soundness m′ → m ≡ m′
    exactness   : Exhausted (status result) → {v : Val τ} → v ∈ answers result ≅ Derivation [] t v
    -- The two agree where both are there.
    same-map    : (x : Exhausted (status result)) {v : Val τ} (m : v ∈ answers result) → to (exactness x) m ≡ soundness m

  -- For every run: the source derivation behind a position.
  source : {v : Val τ} → v ∈ answers result → _yields_ {τ} e v
  source {v} m = from (translation v) (soundness m)

  -- For an exhausted run: all of them, each once.
  complete : Exhausted (status result) → {v : Val τ} → v ∈ answers result ≅ _yields_ {τ} e v
  complete x {v} = exactness x ∘≅ flip≅ (translation v)

  -- The same, listed by position.
  copies : Val τ → Nat
  copies v = count (value-eq τ) v (answers result)

  enumerateD : Exhausted (status result) → (v : Val τ) → Fin (copies v) ≅ Derivation [] t v
  enumerateD x v = positions (value-eq τ) v (answers result) ∘≅ exactness x

  enumerateS : Exhausted (status result) → (v : Val τ) → Fin (copies v) ≅ _yields_ {τ} e v
  enumerateS x v = enumerateD x v ∘≅ flip≅ (translation v)

  -- What the listing must do, and not only how long it is: the entry at a number is
  -- the source derivation behind that very position of the returned list.
  position : (v : Val τ) → Fin (copies v) → v ∈ answers result
  position v = to (positions (value-eq τ) v (answers result))

  ByPosition : (v : Val τ) → (Fin (copies v) → _yields_ {τ} e v) → Set
  ByPosition v list = (j : Fin (copies v)) → list j ≡ source (position v j)

  by-position : (x : Exhausted (status result)) (v : Val τ) → ByPosition v (to (enumerateS x v))
  by-position x v j = cong (from (translation v)) (same-map x (position v j))
open Certificate public

------------------------------------------------------------------------
-- `exact` sends a position where `sound` does

private
  exact-sound  : {A : Set} {v : A} (n : Nat) (δ : Decisions) (t : Tree A) (x : Exhausted (status (search n δ t)))
               → (m : v ∈ answers (search n δ t)) → to (exact n δ t x) m ≡ sound n δ t m
  exact-soundC : {A : Set} {v : A} (d : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A) (x : Exhausted (status (searchC d n δ i l r)))
               → (m : v ∈ answers (searchC d n δ i l r)) → to (exactC d n δ i l r x) m ≡ soundC d n δ i l r m
  exact-sound n δ (ret w)        x (inl p) = refl
  exact-sound n δ (choice i l r) x m = exact-soundC (decided i δ) n δ i l r x m
  exact-soundC (just false) n       δ i l r x m = exact-sound n δ l x m
  exact-soundC (just true)  n       δ i l r x m = exact-sound n δ r x m
  exact-soundC nothing      (suc n) δ i l r x m with ∈-++⁻ (answers (search n ((i , false) ∷ δ) l)) m
  ... | inl a = cong inl (exact-sound n _ l _ a)
  ... | inr b = cong inr (exact-sound n _ r _ b)

  just-injective : {A : Set} {a b : A} → just a ≡ just b → a ≡ b
  just-injective {a = a} e = cong (λ { nothing → a ; (just x) → x }) e

certificate : {τ : Ty} {e : Exp ∅ τ} (t : Tree (Val τ)) → Translation {τ} e t → (n : Nat) → Certificate {τ} e t n (search n [] t)
certificate t s n = record
  { this-run    = refl
  ; translation = s
  ; soundness   = sound n [] t
  ; distinct    = λ m m′ e → just-injective (trans (sym (find-sound n [] t m)) (trans (cong (find n [] t) e) (find-sound n [] t m′)))
  ; exactness   = λ x → exact n [] t x
  ; same-map    = λ x → exact-sound n [] t x
  }
