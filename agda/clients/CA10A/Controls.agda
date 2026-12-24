{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10A, what the four fields don't say, and what they do refute.
module CA10A.Controls where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime using (Tree; Outcome; outcome; answers; status; Exhausted; exhausted; cut)
open import Link.Correct using (value-eq)
open import Meaning.Demand using (Ty; Exp; ∅; Val; _yields_)
open import Search.Certificate using (Certificate; translation; soundness)
open import Search.Programs using (Query; up-to; two-zeros; type; tree; result)
open import Search.Sources using (source-of)
open import Search.UpTo using (certified)
open import CA9C.Observers using (adding; adding-comm; how-many)
open import CA10A.Answers
open import CA10A.Provider
open import CA10A.FromSearch
open import CA10A.FromSource
open import CA10A.Scores

------------------------------------------------------------------------
-- 1. No progress is promised

-- For any program at all, a provider that always stops at once with nothing.
empty-cut : {τ : Ty} (e : Exp ∅ τ) → Answers {τ} e (outcome [] cut)
empty-cut e = record { founded = λ () ; once = λ () ; all = λ () ; agrees = λ () }

-- One answer and a cut, for any derivation that somebody has.
one-answer : {τ : Ty} (e : Exp ∅ τ) (v : Val τ) → _yields_ {τ} e v → Answers {τ} e (outcome (one v) cut)
one-answer {τ} e v d = record
  { founded = λ { (inl p) → at p ; (inr ()) } ; once = only ; all = λ () ; agrees = λ () }
  where
  at : {w : Val τ} → v ≡ w → _yields_ {τ} e w
  at p = subst (_yields_ {τ} e) p d
  only : {w : Val τ} (m m′ : w ∈ one v) → _ → m ≡ m′
  only (inl p)  (inl q)  _ = cong inl (unique (value-eq τ) p q)
  only (inl _)  (inr ()) _
  only (inr ())

-- So a larger budget may lose what a smaller one returned.
unsteady : Nat → Outcome Nat
unsteady zero    = outcome (one 2) cut
unsteady (suc _) = outcome (one 1) cut

unsteady-answers : (n : Nat) → Answers {type (up-to 2)} (source-of (up-to 2)) (unsteady n)
unsteady-answers zero    = one-answer _ 2 (founded (searched (up-to 2) 2) (inl refl))
unsteady-answers (suc _) = one-answer _ 1 (founded (searched (up-to 2) 2) (inr (inl refl)))

not-kept : (2 ∈ answers (unsteady 0) → 2 ∈ answers (unsteady 1)) → ⊥
not-kept keeps = none (keeps (inl refl))
  where
  none : 2 ∈ one 1 → ⊥
  none (inl ())
  none (inr ())

------------------------------------------------------------------------
-- 2. Which branch ran isn't promised

-- Any rearrangement of the source derivations of each value, put into BOTH forward
-- maps and undone in the inverse, gives another certificate of the same outcome.
module _ {τ : Ty} {e : Exp ∅ τ} {r : Outcome (Val τ)} (π : (v : Val τ) → _yields_ {τ} e v ≅ _yields_ {τ} e v) where

  relabel : Answers {τ} e r → Answers {τ} e r
  relabel a = record
    { founded = λ {v} m → to (π v) (founded a m)
    ; once    = λ {v} m m′ p → once a m m′ (trans (sym (from-to (π v) _)) (trans (cong (from (π v)) p) (from-to (π v) _)))
    ; all     = λ x {v} → all a x ∘≅ π v
    ; agrees  = λ x {v} m → cong (to (π v)) (agrees a x m)
    }

  -- The separate law is relative to a translation: rearranged as well, that restores it.
  relabel-translation : {D : Val τ → Set} → ((v : Val τ) → _yields_ {τ} e v ≅ D v) → (v : Val τ) → _yields_ {τ} e v ≅ D v
  relabel-translation s v = iso (from (π v)) (to (π v)) (to-from (π v)) (from-to (π v)) ∘≅ s v

  relabel-follows : {D : Val τ → Set} (a : Answers {τ} e r) (s : (v : Val τ) → _yields_ {τ} e v ≅ D v) (read : {v : Val τ} → v ∈ answers r → D v)
                  → Follows a s read → Follows (relabel a) (relabel-translation s) read
  relabel-follows a s read f {v} m = trans (cong (to (s v)) (from-to (π v) (founded a m))) (f m)

-- One value listed twice by a finished run: its two source derivations exchanged, by way
-- of the positions that list them. For any program and any certificate `a` of that list.
module Twice {τ : Ty} {e : Exp ∅ τ} {w : Val τ} (a : Answers {τ} e (outcome (w ∷ w ∷ []) exhausted)) where

  first second : w ∈ (w ∷ w ∷ [])
  first  = inl refl
  second = inr (inl refl)

  private
    turn : {v : Val τ} → v ∈ (w ∷ w ∷ []) → v ∈ (w ∷ w ∷ [])
    turn (inl p)       = inr (inl p)
    turn (inr (inl p)) = inl p
    turn (inr (inr ()))
    twice : {v : Val τ} (m : v ∈ (w ∷ w ∷ [])) → turn (turn m) ≡ m
    twice (inl p)       = refl
    twice (inr (inl p)) = refl
    twice (inr (inr ()))
    there : {v : Val τ} → _yields_ {τ} e v → _yields_ {τ} e v
    there d = founded a (turn (position a tt d))
    there-of : {v : Val τ} (m : v ∈ (w ∷ w ∷ [])) → there (founded a m) ≡ founded a (turn m)
    there-of m = cong (λ k → founded a (turn k)) (once a _ m (position-founded a tt (founded a m)))
    back : {v : Val τ} (d : _yields_ {τ} e v) → there (there d) ≡ d
    back d = trans (there-of (turn (position a tt d))) (trans (cong (founded a) (twice (position a tt d))) (position-founded a tt d))

  exchange : (v : Val τ) → _yields_ {τ} e v ≅ _yields_ {τ} e v
  exchange v = iso there there back back

  swapped : Answers {τ} e (outcome (w ∷ w ∷ []) exhausted)
  swapped = relabel exchange a

  -- The swapped reader gives the first position the second derivation,
  swapped-first : founded swapped first ≡ founded a second
  swapped-first = there-of first

  apart : founded a first ≡ founded a second → ⊥
  apart p = differ (once a first second p)
    where
    differ : first ≡ second → ⊥
    differ ()

  -- so it isn't the original reader at that very position.
  readers-differ : founded swapped first ≡ founded a first → ⊥
  readers-differ p = apart (trans (sym p) swapped-first)

  -- With the reader fixed, the same exchange of the bijection alone is no certificate:
  -- the equation that `agrees` asks for fails.
  fixed-reader : ({v : Val τ} (m : v ∈ (w ∷ w ∷ [])) → to (all a tt ∘≅ exchange v) m ≡ founded a m) → ⊥
  fixed-reader f = readers-differ (trans (sym (agrees swapped tt first)) (f first))

  -- And a law that the original meets excludes the swap.
  swapped-strays : {D : Val τ → Set} (s : (v : Val τ) → _yields_ {τ} e v ≅ D v) (read : {v : Val τ} → v ∈ (w ∷ w ∷ []) → D v)
                 → Follows a s read → Follows swapped s read → ⊥
  swapped-strays s read f g = readers-differ (follows-unique swapped a s read g f first)

  -- Placed in any other finished provider, the two readers cross.
  module _ {r : Outcome (Val τ)} (b : Answers {τ} e r) (y : Exhausted (status r)) where
    crossed : part-of swapped b y first ≡ part-of a b y second
    crossed = cong (position b y) swapped-first
    moved : part-of swapped b y first ≡ part-of a b y first → ⊥
    moved p = apart (sym (cong (founded a) (part-of-once a b y second first (trans (sym crossed) p))))

-- For CA8's search the law is met, so there the swap is excluded.
module Searched {τ : Ty} {e : Exp ∅ τ} {t : Tree (Val τ)} {n : Nat} {w : Val τ} (c : Certificate {τ} e t n (outcome (w ∷ w ∷ []) exhausted)) where
  open Twice (from-certificate c) public

  Excluded : Set
  Excluded = Follows swapped (translation c) (soundness c) → ⊥

  excluded : Excluded
  excluded = swapped-strays (translation c) (soundness c) (certificate-follows c)

-- The pair of zeros is such a program. Its first branch is listed first. The proofs
-- above are about any certificate, since Agda takes minutes to compare closed ones.
_ : result two-zeros 1 ≡ outcome ((0 , 0) ∷ (0 , 0) ∷ []) exhausted
_ = refl

module Zeros = Searched {type two-zeros} {source-of two-zeros} {tree two-zeros} (certified two-zeros 1)

swapped : Answers {type two-zeros} (source-of two-zeros) (result two-zeros 1)
swapped = Zeros.swapped

different-first : founded Zeros.swapped Zeros.first ≡ founded (from-certificate (certified two-zeros 1)) Zeros.first → ⊥
different-first = Zeros.readers-differ

not-following : Zeros.Excluded
not-following = Zeros.excluded

------------------------------------------------------------------------
-- 3. What no provider can claim: a finished list with an answer lost, doubled or wrong

module _ {e : Exp ∅ (type (up-to 2))} (b : Answers {type (up-to 2)} e (outcome (2 ∷ 1 ∷ 0 ∷ []) exhausted)) where

  private
    size : {s : Outcome Nat} → Answers {type (up-to 2)} e s → Exhausted (status s) → how-many (answers s) ≡ 3
    size a y = one-score a b y tt adding adding-comm (λ _ → 1)

  no-lost : Answers {type (up-to 2)} e (outcome (2 ∷ 1 ∷ []) exhausted) → ⊥
  no-lost a = small (size a tt)
    where
    small : 2 ≡ 3 → ⊥
    small ()

  no-doubled : Answers {type (up-to 2)} e (outcome (2 ∷ 1 ∷ 0 ∷ 0 ∷ []) exhausted) → ⊥
  no-doubled a = large (size a tt)
    where
    large : 4 ≡ 3 → ⊥
    large ()

  no-wrong : Answers {type (up-to 2)} e (outcome (2 ∷ 1 ∷ 1 ∷ []) exhausted) → ⊥
  no-wrong a = nowhere (part-of b a tt (inr (inr (inl refl))))
    where
    nowhere : 0 ∈ (2 ∷ 1 ∷ 1 ∷ []) → ⊥
    nowhere (inl ())
    nowhere (inr (inl ()))
    nowhere (inr (inr (inl ())))
    nowhere (inr (inr (inr ())))

lost : Answers {type (up-to 2)} (source-of (up-to 2)) (outcome (2 ∷ 1 ∷ []) exhausted) → ⊥
lost = no-lost (searched (up-to 2) 2)
doubled : Answers {type (up-to 2)} (source-of (up-to 2)) (outcome (2 ∷ 1 ∷ 0 ∷ 0 ∷ []) exhausted) → ⊥
doubled = no-doubled (searched (up-to 2) 2)
wrong : Answers {type (up-to 2)} (source-of (up-to 2)) (outcome (2 ∷ 1 ∷ 1 ∷ []) exhausted) → ⊥
wrong = no-wrong (searched (up-to 2) 2)
