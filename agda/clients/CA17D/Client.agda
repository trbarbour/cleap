{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA17D, what follows for a client: CA14G's theorems for lists hold with compressed
-- stores. Rounds with any limits return the same, no answer is lost or given twice, and
-- each one is found after the same number of transitions.
module CA17D.Client where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA11C.Compressed using (leaf)
open import CA11C.Agreement using () renaming (start to nothing-decided)
open import CA11F.Machine using (onto)
open import CA11F.Work using (cost; total)
open import CA14G.Machine using (module Keep)
import CA14G.Demand as D
open import CA14G.Rounds as R using (Empty)
open import CA17D.Machine
open import CA17D.Same

private variable
  A : Set

------------------------------------------------------------------------
-- Any list of limits, each round run to its end: CA14G.Rounds.keeping, with tries. The
-- quota is what the list version needs, which is a count and no guess.

module _ (x : Tree A) where

  private
    along : Keep.State A → State A → List Nat → List (Outcome A)
    along ρ σ []       = []
    along ρ σ (g ∷ gs) = outcome (fst (collect σ′)) (finished (later σ′)) ∷ along (snd (Keep.collect ρ′)) (snd (collect σ′)) gs
      where
      q  = total (Keep.now (Keep.raise g ρ))
      σ′ = resume q (raise g σ)
      ρ′ = Keep.resume q (Keep.raise g ρ)

    outcome≡ : {xs ys : List A} {p q : Status} → xs ≡ ys → p ≡ q → outcome xs p ≡ outcome ys q
    outcome≡ refl refl = refl

    _∷≡_ : {B : Set} {x y : B} {xs ys : List B} → x ≡ y → xs ≡ ys → x ∷ xs ≡ y ∷ ys
    refl ∷≡ refl = refl

    round : (σ : State A) (ρ : Keep.State A) → σ ≈ ρ
          → outcome (fst (collect σ)) (finished (later σ)) ≡ outcome (fst (Keep.collect ρ)) (Keep.finished (Keep.later ρ))
    round σ ρ e = outcome≡ (fst (collect-alike σ ρ e)) (same-status (later σ) (Keep.later ρ) (waiting∼ e))

    along-is : (ρ : Keep.State A) (σ : State A) → σ ≈ ρ → (gs : List Nat) → along ρ σ gs ≡ R.kept-from [] x ρ gs
    along-is ρ σ e []       = refl
    along-is ρ σ e (g ∷ gs) = round σ′ ρ′ e′ ∷≡ along-is _ _ (snd (collect-alike σ′ ρ′ e′)) gs
      where
      q  = total (Keep.now (Keep.raise g ρ))
      σ′ = resume q (raise g σ)
      ρ′ = Keep.resume q (Keep.raise g ρ)
      e′ = resume-alike q (raise g σ) (Keep.raise g ρ) (raise-alike g σ ρ e)

  rounds : Nat → List Nat → List (Outcome A)
  rounds n gs = outcome (fst (collect σ)) (finished (later σ)) ∷ along (snd (Keep.collect ρ)) (snd (collect σ)) gs
    where
    σ = resume (cost n [] x) (start n leaf x)
    ρ = Keep.resume (cost n [] x) (Keep.start n [] x)

  rounds-are : (n : Nat) (gs : List Nat) → rounds n gs ≡ R.keeping [] x n gs
  rounds-are n gs = round σ ρ e ∷≡ along-is _ _ (snd (collect-alike σ ρ e)) gs
    where
    σ = resume (cost n [] x) (start n leaf x)
    ρ = Keep.resume (cost n [] x) (Keep.start n [] x)
    e = resume-alike (cost n [] x) (start n leaf x) (Keep.start n [] x) (start-alike n leaf [] nothing-decided x)

  -- So the first round is the runtime's search, and each later one adds its band of prices.
  rounds-mean : (n : Nat) (gs : List Nat) → rounds n gs ≡ search n [] x ∷ R.expected [] x n gs
  rounds-mean n gs = trans (rounds-are n gs) (R.keeping-is [] x n gs)

------------------------------------------------------------------------
-- Any requests

module _ (grow : Nat → Nat) (n g : Nat) (x : Tree A) (qs : List (Nat × Nat)) where

  private
    end = snd (requests grow qs (opening n g x))
    old = snd (D.requests grow qs (D.opening n g [] x))
    out = D.given (fst (requests grow qs (opening n g x)))
    same = same-chunks grow qs (opening n g x) (D.opening n g [] x) (opening-alike n g x)
    out≡ = cong D.given (fst same)

    moved : {xs ys : List A} {v : A} → xs ≡ ys → v ∈ xs ≅ v ∈ ys
    moved refl = id≅

    nothing-held : (σ : State A) (ρ : Keep.State A) → σ ≈ ρ → Empty (latest σ) → Empty (Keep.latest ρ)
    nothing-held σ ρ e = subst Empty (answers≡ e)

  chunks : fst (requests grow qs (opening n g x)) ≡ fst (D.requests grow qs (D.opening n g [] x))
  chunks = fst same

  -- At any time each derivation of the tree is behind one answer that was given, or one
  -- part of what is left, and behind no other.
  accounted : {v : A} → (v ∈ out) ⊎ D.Behind (Keep.now′ old) v ≅ Derivation [] x v
  accounted = (moved out≡ ⊎≅ id≅) ∘≅ D.accounted grow n g [] x qs

  -- When nothing is left here, the client has every answer once.
  complete : Empty (latest (now′ end)) → Done (now′ end) → {v : A} → v ∈ out ≅ Derivation [] x v
  complete e d = moved out≡ ∘≅ D.complete grow n g [] x qs
    (nothing-held (now′ end) (Keep.now′ old) (now≈ (snd same)) e) (same-end (now′ end) (Keep.now′ old) (now≈ (snd same)) d)

------------------------------------------------------------------------
-- No answer is out of reach

ticks : (Nat → Nat) → Nat → Search A → Search A
ticks grow zero    s = s
ticks grow (suc q) s = ticks grow q (tick grow s)

ticks-alike : (grow : Nat → Nat) (q : Nat) (s : Search A) (r : Keep.Search A) → s ≈ˢ r → ticks grow q s ≈ˢ D.ticks grow q r
ticks-alike grow zero    s r e = e
ticks-alike grow (suc q) s r e = ticks-alike grow q _ _ (tick-alike grow s r e)

-- For every price f there is a limit m, at least f, so that after the transitions of a
-- search with limit m, and at most f more, exactly the answers up to m are held.
in-reach : (grow : Nat → Nat) (x : Tree A) (n g f : Nat)
         → Σ Nat λ m → Σ Nat λ r → (f ≤ m) × (r ≤ f)
         × ({v : A} → v ∈ latest (now′ (ticks grow (cost m [] x + r) (opening n g x))) ≅ v ∈ answers (search m [] x))
in-reach {A} grow x n g f with D.in-reach grow [] x n g f
... | m , r , p , p′ , (_ , b) = m , r , p , p′ ,
  λ {v} → subst (λ vs → v ∈ vs ≅ v ∈ answers (search m [] x)) (sym (answers≡ (now≈ (ticks-alike grow (cost m [] x + r) _ _ (opening-alike n g x))))) b
