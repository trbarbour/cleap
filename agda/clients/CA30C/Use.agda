{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30C, what the user of a CA19F package runs: CA29S's client that tries a path, with
-- the test of this step. It gives the test the solver's own list, which has each key of the
-- sum once and is there already. The replies are equal, so CA29S's theorems hold for them.
module CA30C.Use where

open import Kics.Base
open import Kics.Bag using (sym; cong; subst)
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Assignments using (Assignment)
open import CA19F.Package using (Offer; Route; hints-for; plain; route; tree)
open import CA19F.Program using (Point)
open import CA20F.Judge using (Verdict; it-is; unknown; Why)
open import CA20F.Support using (support)
open import CA20F.Use using (the-sum's)
open import CA22O.Right using (same-sum-keys)
open import CA22O.Use using (Indexes; sum-keys)
open import CA23Q.Use using (quick-with-one)
open import CA24P.Package using (both-indexes)
open import CA27B.Numbers using (go-on)
open import CA28O.Preset using (route-after; tree-after)
open import CA28O.Use using (one-search; if-shown)
open import CA28O.Way using (Decided)
open import CA29S.Meet using (Witness; Witness-route; witness?; witness-route?)
import CA29S.Use as Landed
open import CA30C.Once using (Met; met?; once-route?)
open import CA30C.Path

private
  -- Only application in a proof. The compiled program makes the argument once (CA20H).
  once : {A B : Set} → (A → B) → A → B
  once f x = f x

-- The path is looked at only when the status isn't known.
module _ {P : Set} (d : Decided P) where

  tell : Verdict → Verdict
  tell (it-is s)   = it-is s
  tell (unknown w) = if-shown d w

  all-tell : List (Nat × Nat) × Verdict → List (Nat × Nat) × Verdict
  all-tell (xs , w) = xs , tell w

module _ (k m : Nat) where

  -- One list of keys, for the solver, for the status and for the path
  tried-on : Assignment → Nat → Point → List ID → List (Nat × Nat) × Verdict
  tried-on e t P ks = once (all-tell (met? e [] P ks)) (quick-with-one k m both-indexes the-sum's t P ks)

  tried : Assignment → Route → Tree (Nat × Nat) → List (Nat × Nat) × Verdict
  tried e (hints-for t P) T = once (tried-on e t P) (sum-keys (Indexes.gathering both-indexes) P)
  tried e plain           T = one-search k m plain T

  -- With the path of some decisions, by their index
  tried-path : Decisions → Route → Tree (Nat × Nat) → List (Nat × Nat) × Verdict
  tried-path ρ = tried (follow (bits ρ))

  -- After the decisions `δ`, which are taken first
  module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) (δ : Decisions) where

    ask-tried : Assignment → List (Nat × Nat) × Verdict
    ask-tried p = tried p (route-after δ (route o s γ)) (tree-after δ (tree o s γ))

    ask-path : Decisions → List (Nat × Nat) × Verdict
    ask-path ρ = tried-path ρ (route-after δ (route o s γ)) (tree-after δ (tree o s γ))

------------------------------------------------------------------------
-- The same decision as CA29S's test, for any path and any route

shown : {P : Set} → Decided P → Bool
shown (inl _) = true
shown (inr _) = false

private
  no : {A : Set} → ⊥ → A
  no ()

  -- Two answers to the same question
  agree : {P Q : Set} → (P → Q) → (Q → P) → (p : Decided P) (q : Decided Q) → shown p ≡ shown q
  agree f g (inl _) (inl _) = refl
  agree f g (inr _) (inr _) = refl
  agree f g (inl p) (inr n) = no (n (f p))
  agree f g (inr n) (inl q) = no (n (g q))

  if-same : {P Q : Set} (p : Decided P) (q : Decided Q) → shown p ≡ shown q → (w : Why) → if-shown p w ≡ if-shown q w
  if-same (inl _) (inl _) h  w = refl
  if-same (inr _) (inr _) h  w = refl
  if-same (inl _) (inr _) () w
  if-same (inr _) (inl _) () w

same-answer : (e : Assignment) (r : Route) → shown (once-route? e r) ≡ shown (witness-route? e r)
same-answer e r = agree (λ w → w) (λ w → w) (once-route? e r) (witness-route? e r)

same-answer-path : (ρ : Decisions) (r : Route) → shown (path-route? ρ r) ≡ shown (witness-route? (go-on ρ) r)
same-answer-path ρ r = agree (witness-same (same-path ρ) r) (witness-same (λ i → sym (same-path ρ i)) r) (path-route? ρ r) (witness-route? (go-on ρ) r)

-- The list of the evidence, however it was made
same-answer-on : (e e′ : Assignment) → ((i : ID) → e i ≡ e′ i) → (t : Nat) (P : Point) (ks : List ID) → ks ≡ support P
               → shown (met? e [] P ks) ≡ shown (witness? e′ [] P)
same-answer-on e e′ h t P ks refl = agree (witness-same h (hints-for t P)) (witness-same (λ i → sym (h i)) (hints-for t P)) (met? e [] P ks) (witness? e′ [] P)

module _ (k m : Nat) where

  private
    same-tell : {P : Set} (d : Decided P) (e : Assignment) (r : Route) → shown d ≡ shown (witness-route? e r)
              → (q : List (Nat × Nat) × Verdict) → all-tell d q ≡ Landed.all-told-by e r q
    same-tell d e r h (xs , it-is s)   = refl
    same-tell d e r h (xs , unknown w) = cong (xs ,_) (if-same d (witness-route? e r) h w)

  -- The whole reply: the list, and what is told about the status. For paths with the same bits
  same-tried : (e e′ : Assignment) → ((i : ID) → e i ≡ e′ i) → (r : Route) (T : Tree (Nat × Nat)) → tried k m e r T ≡ Landed.tried k m e′ r T
  same-tried e e′ h (hints-for t P) T = same-tell (met? e [] P ks) e′ (hints-for t P) (same-answer-on e e′ h t P ks (same-sum-keys true P)) (one-search k m (hints-for t P) T)
    where
    ks = sum-keys true P
  same-tried e e′ h plain           T = refl

  same-tried-path : (ρ : Decisions) (r : Route) (T : Tree (Nat × Nat)) → tried-path k m ρ r T ≡ Landed.tried k m (go-on ρ) r T
  same-tried-path ρ = same-tried (follow (bits ρ)) (go-on ρ) (same-path ρ)

  module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) (δ : Decisions) where

    same-ask : (p : Assignment) → ask-tried k m o s γ δ p ≡ Landed.ask-tried k m o s γ δ p
    same-ask p = same-tried p p (λ _ → refl) (route-after δ (route o s γ)) (tree-after δ (tree o s γ))

    same-ask-path : (ρ : Decisions) → ask-path k m o s γ δ ρ ≡ Landed.ask-tried k m o s γ δ (go-on ρ)
    same-ask-path ρ = same-tried-path ρ (route-after δ (route o s γ)) (tree-after δ (tree o s γ))
