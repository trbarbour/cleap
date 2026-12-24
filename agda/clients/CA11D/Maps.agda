{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11D: maps between the positions of two certified outcomes of ONE source
-- program that keep the source derivation. The certificates say nothing about how their
-- outcomes were found, so a step to more fuel, to the other order and to another store
-- are all such maps, and each square made of them commutes.
module CA11D.Maps where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime using (Outcome; answers; status; Exhausted)
open import Meaning.Demand using (Ty; Exp; ∅; Val; _yields_)
open import CA10A.Answers
import CA11D.Unique as U

module _ {τ : Ty} {e : Exp ∅ τ} where

  infix 2 _⇒_
  record _⇒_ {r s : Outcome (Val τ)} (a : Answers {τ} e r) (b : Answers {τ} e s) : Set where
    constructor keeping
    field
      move  : {v : Val τ} → v ∈ answers r → v ∈ answers s
      keeps : {v : Val τ} (m : v ∈ answers r) → founded b (move m) ≡ founded a m
  open _⇒_ public

  private variable
    r s t u : Outcome (Val τ)

  stay : (a : Answers {τ} e r) → a ⇒ a
  stay a = keeping (λ m → m) (λ _ → refl)

  infixl 3 _then_
  _then_ : {a : Answers {τ} e r} {b : Answers {τ} e s} {c : Answers {τ} e t} → a ⇒ b → b ⇒ c → a ⇒ c
  f then g = keeping (λ m → move g (move f m)) (λ m → trans (keeps g (move f m)) (keeps f m))

  -- Of the certificates only `founded` and the target's `once` are used: no status, no
  -- `all`, no `agrees`, and nothing about the source's `once`. So it holds at cuts.
  one-map : {a : Answers {τ} e r} {b : Answers {τ} e s} (f g : a ⇒ b) {v : Val τ} (m : v ∈ answers r) → move f m ≡ move g m
  one-map {a = a} {b = b} f g = U.only-one (founded b) (once b) (move f) (move g) (λ m → trans (keeps f m) (sym (keeps g m)))

  -- Any two ways round, through any two corners.
  square : {a : Answers {τ} e r} {b : Answers {τ} e s} {b′ : Answers {τ} e t} {c : Answers {τ} e u}
         → (f : a ⇒ b) (g : b ⇒ c) (f′ : a ⇒ b′) (g′ : b′ ⇒ c) {v : Val τ} (m : v ∈ answers r) → move g (move f m) ≡ move g′ (move f′ m)
  square f g f′ g′ = one-map (f then g) (f′ then g′)

  -- The source's `once` gives another thing: no two occurrences are put together.
  apart : {a : Answers {τ} e r} {b : Answers {τ} e s} (f : a ⇒ b) {v : Val τ} (m m′ : v ∈ answers r) → move f m ≡ move f m′ → m ≡ m′
  apart {a = a} {b = b} f m m′ p = once a m m′ (trans (sym (keeps f m)) (trans (cong (founded b) p) (keeps f m′)))

  -- That there is a map at all needs more. A finished target is enough; CA11D.Square and
  -- CA11D.Store have others, which work at cuts too.
  into-finished : (a : Answers {τ} e r) (b : Answers {τ} e s) → Exhausted (status s) → a ⇒ b
  into-finished a b y = keeping (part-of a b y) (part-of-founded a b y)

  -- One outcome with two certificates: maps out of them into one target meet at a
  -- position exactly if the two certificates give it the same label.
  module _ {a a′ : Answers {τ} e r} {b : Answers {τ} e s} (f : a ⇒ b) (g : a′ ⇒ b) {v : Val τ} (m : v ∈ answers r) where

    same-label→meet : founded a m ≡ founded a′ m → move f m ≡ move g m
    same-label→meet = U.meet (founded b) (founded a) (founded a′) (move f) (move g) (keeps f) (keeps g) (once b) m

    meet→same-label : move f m ≡ move g m → founded a m ≡ founded a′ m
    meet→same-label = U.met (founded b) (founded a) (founded a′) (move f) (move g) (keeps f) (keeps g) m
