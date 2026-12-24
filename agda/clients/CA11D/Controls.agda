{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11D, the controls: one label changed, under one fixed translation. The outcome
-- is the same, so what is printed is the same, and the certificate is still an
-- `Answers`. The square then fails at that very position and at no other.
module CA11D.Controls where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Link.Correct using (value-eq)
open import Meaning.Demand using (Ty; Exp; ∅; Val; _yields_)
open import Search.Programs using (two-zeros)
open import CA10A.Answers
open import CA10A.Controls using (relabel)
import CA10F.Workload as W
open import CA10J.Linked
open import CA10J.RightFirst
open import CA11D.Maps
open import CA11D.Square

------------------------------------------------------------------------
-- A finished certificate `b` lists the derivations, so an exchange of its positions is
-- an exchange of derivations. Put into any other certificate `a` of the source, it
-- moves what `a` places in `b` in just that way.

module Exchange {τ : Ty} {e : Exp ∅ τ} {s : Outcome (Val τ)} (b : Answers {τ} e s) (y : Exhausted (status s))
  (turned : {v : Val τ} → v ∈ answers s → v ∈ answers s) (twice : {v : Val τ} (m : v ∈ answers s) → turned (turned m) ≡ m) where

  private
    there : {v : Val τ} → _yields_ {τ} e v → _yields_ {τ} e v
    there d = founded b (turned (position b y d))
    there-of : {v : Val τ} (m : v ∈ answers s) → there (founded b m) ≡ founded b (turned m)
    there-of m = cong (λ k → founded b (turned k)) (once b _ m (position-founded b y (founded b m)))
    back : {v : Val τ} (d : _yields_ {τ} e v) → there (there d) ≡ d
    back d = trans (there-of (turned (position b y d))) (trans (cong (founded b) (twice (position b y d))) (position-founded b y d))

  exchange : (v : Val τ) → _yields_ {τ} e v ≅ _yields_ {τ} e v
  exchange v = iso there there back back

  module _ {r : Outcome (Val τ)} (a : Answers {τ} e r) where

    changed : Answers {τ} e r
    changed = relabel exchange a

    changed-place : {v : Val τ} (m : v ∈ answers r) → part-of changed b y m ≡ turned (part-of a b y m)
    changed-place m = once b _ _ (position-founded b y (there (founded a m)))

    -- A label is changed exactly where the exchange moves its place.
    label-moves : {v : Val τ} (m : v ∈ answers r) → founded a m ≡ founded changed m → part-of a b y m ≡ turned (part-of a b y m)
    label-moves m p = trans (same-label→meet (into-finished a b y) (into-finished changed b y) m p) (changed-place m)
    label-stays : {v : Val τ} (m : v ∈ answers r) → part-of a b y m ≡ turned (part-of a b y m) → founded a m ≡ founded changed m
    label-stays m p = meet→same-label (into-finished a b y) (into-finished changed b y) m (trans p (sym (changed-place m)))

    -- Where it is, no pair of routes meets, whatever the target and however they go.
    no-square : {v : Val τ} (m : v ∈ answers r) → (part-of a b y m ≡ turned (part-of a b y m) → ⊥)
              → {u : Outcome (Val τ)} {c : Answers {τ} e u} (f : a ⇒ c) (g : changed ⇒ c) → move f m ≡ move g m → ⊥
    no-square m apart f g p = apart (label-moves m (meet→same-label f g m p))

------------------------------------------------------------------------
-- One label alone. A finished run lists a value at its second and third position, and a
-- cut one has found the third only. Any program, since Agda needs more memory than there
-- is to compare the certificates of a closed one.

module One-label {τ : Ty} {e : Exp ∅ τ} {w₀ w z : Val τ} {ws : List (Val τ)}
  (a : Answers {τ} e (outcome (w ∷ z ∷ []) cut)) (b : Answers {τ} e (outcome (w₀ ∷ w ∷ w ∷ ws) exhausted)) (grow : a ⇒ b)
  (third : move grow (inl refl) ≡ inr (inr (inl refl))) (rest : z ∈ ws) (later : move grow (inr (inl refl)) ≡ inr (inr (inr rest))) (z≢w : z ≡ w → ⊥) where

  first : w ∈ (w ∷ z ∷ [])
  first = inl refl
  last : z ∈ (w ∷ z ∷ [])
  last = inr (inl refl)

  private
    second-third : {v : Val τ} → v ∈ (w₀ ∷ w ∷ w ∷ ws) → v ∈ (w₀ ∷ w ∷ w ∷ ws)
    second-third (inl p)             = inl p
    second-third (inr (inl p))       = inr (inr (inl p))
    second-third (inr (inr (inl p))) = inr (inl p)
    second-third (inr (inr (inr m))) = inr (inr (inr m))
    twice : {v : Val τ} (m : v ∈ (w₀ ∷ w ∷ w ∷ ws)) → second-third (second-third m) ≡ m
    twice (inl p)             = refl
    twice (inr (inl p))       = refl
    twice (inr (inr (inl p))) = refl
    twice (inr (inr (inr m))) = refl
    module X = Exchange b tt second-third twice
    -- The client's own lookup is the map that grows, by uniqueness.
    looked : {v : Val τ} (m : v ∈ (w ∷ z ∷ [])) → part-of a b tt m ≡ move grow m
    looked = one-map (into-finished a b tt) grow
    differ : _≡_ {A = w ∈ (w₀ ∷ w ∷ w ∷ ws)} (inr (inr (inl refl))) (inr (inl refl)) → ⊥
    differ ()

  -- The first answer is said to be the other copy, which this run hasn't found.
  relabelled : Answers {τ} e (outcome (w ∷ z ∷ []) cut)
  relabelled = X.changed a

  unchanged : founded a last ≡ founded relabelled last
  unchanged = X.label-stays a last (trans here (sym (cong second-third here)))
    where here = trans (looked last) later

  -- No two routes meet at that answer, whatever the target.
  defeated : {u : Outcome (Val τ)} {c : Answers {τ} e u} (f : a ⇒ c) (g : relabelled ⇒ c) → move f first ≡ move g first → ⊥
  defeated = X.no-square a first λ p → differ (trans (sym here) (trans p (cong second-third here)))
    where here = trans (looked first) third

  -- A client that places it in the finished run is told the other place,
  its-place : part-of a b tt first ≡ inr (inr (inl refl))
  its-place = trans (looked first) third
  wrong-place : part-of relabelled b tt first ≡ inr (inl refl)
  wrong-place = trans (X.changed-place a first) (cong second-third its-place)

  -- and into a run that found what `a` found there isn't even a map. The uniqueness
  -- lemma promises none.
  no-map : {u : Outcome (Val τ)} {c : Answers {τ} e u} → c ⇒ a → relabelled ⇒ c → ⊥
  no-map back g = defeated (stay a) (g then back) (only (move back (move g first)))
    where
    only : (m : w ∈ (w ∷ z ∷ [])) → first ≡ m
    only (inl p)       = cong inl (unique (value-eq τ) refl p)
    only (inr (inl p)) = ⊥-elim (z≢w p)
    only (inr (inr ()))

------------------------------------------------------------------------
-- A finished run that lists nothing else has no such certificate: with one label
-- changed, two positions would have the same. Both can be exchanged.

module Both-labels {τ : Ty} {e : Exp ∅ τ} {w : Val τ} (a : Answers {τ} e (outcome (w ∷ w ∷ []) exhausted)) where

  private
    other : {v : Val τ} → v ∈ (w ∷ w ∷ []) → v ∈ (w ∷ w ∷ [])
    other (inl p)       = inr (inl p)
    other (inr (inl p)) = inl p
    other (inr (inr ()))
    twice : {v : Val τ} (m : v ∈ (w ∷ w ∷ [])) → other (other m) ≡ m
    twice (inl p)       = refl
    twice (inr (inl p)) = refl
    twice (inr (inr ()))
    module X = Exchange a tt other twice
    looked : {v : Val τ} (m : v ∈ (w ∷ w ∷ [])) → part-of a a tt m ≡ m
    looked = one-map (into-finished a a tt) (stay a)
    moved : {v : Val τ} (m : v ∈ (w ∷ w ∷ [])) → m ≡ other m → ⊥
    moved (inl p) ()
    moved (inr (inl p)) ()
    moved (inr (inr ()))

  exchanged : Answers {τ} e (outcome (w ∷ w ∷ []) exhausted)
  exchanged = X.changed a

  defeated : {u : Outcome (Val τ)} {c : Answers {τ} e u} (f : a ⇒ c) (g : exchanged ⇒ c) {v : Val τ} (m : v ∈ (w ∷ w ∷ [])) → move f m ≡ move g m → ⊥
  defeated f g m = X.no-square a m (λ p → moved m (trans (sym (looked m)) (trans p (cong other (looked m))))) f g

  -- One label alone: with the second position kept, the first can't take its label.
  not-one-alone : (c : Answers {τ} e (outcome (w ∷ w ∷ []) exhausted)) → founded c (inr (inl refl)) ≡ founded a (inr (inl refl))
                → founded c (inl refl) ≡ founded a (inr (inl refl)) → ⊥
  not-one-alone c kept taken = differ (once c (inl refl) (inr (inl refl)) (trans taken (sym kept)))
    where
    differ : _≡_ {A = w ∈ (w ∷ w ∷ [])} (inl refl) (inr (inl refl)) → ⊥
    differ ()

------------------------------------------------------------------------
-- Two programs. Independent draws at n = 1 with fuel 2 give one (1,0) and one (0,0), and
-- are cut. With fuel 3 there are two of each.

draws zeros : Linked
draws = member W.independent 1
zeros = query two-zeros

_ : leftward draws 2 ≡ outcome ((1 , 0) ∷ (0 , 0) ∷ []) cut
_ = refl
_ : leftward draws 3 ≡ outcome ((1 , 1) ∷ (1 , 0) ∷ (1 , 0) ∷ (0 , 1) ∷ (0 , 0) ∷ (0 , 0) ∷ []) exhausted
_ = refl

module Draws = One-label {ty draws} {source draws} (left-first draws 2) (left-first draws 3) (grow-left draws 2 3 tt) refl (inr (inr (inl refl))) refl (λ ())

-- Both ways round the true square, against any route that believes the label.
defeated-square : (g : Draws.relabelled ⇒ right-first draws 3)
                → move (turn draws 3) (move (grow-left draws 2 3 tt) Draws.first) ≡ move g Draws.first → ⊥
defeated-square = Draws.defeated (grow-left draws 2 3 tt then turn draws 3)

-- At the fuel of the cut the right-first run has found the same, so there is no map to it.
no-map-across : Draws.relabelled ⇒ right-first draws 2 → ⊥
no-map-across = Draws.no-map (turn-back draws 2)

module Zeros = Both-labels {ty zeros} {source zeros} (left-first zeros 1)
