{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10A: what a client may rely on, given a source program, an outcome and a
-- reader of positions. The type names no tree, no fuel and no search. For a value `v`
--
--   `v ∈ answers r`      the positions of `v` in the returned list
--   `e yields v`         the derivations of `v` in the source
--
-- Nothing here says that a provider ever finishes, or which branch actually ran:
-- CA10A.Controls shows that both would be too much to ask of the four fields.
module CA10A.Answers where

open import Kics.Base
open import Kics.Bag
open import Kics.Outcome using (Outcome; answers; status; Exhausted)
open import Meaning.Demand using (Ty; Exp; ∅; Val; _yields_)

record Answers {τ : Ty} (e : Exp ∅ τ) (r : Outcome (Val τ)) : Set where
  field
    -- The reader: after any run, a position has a source derivation, and no two share one.
    founded : {v : Val τ} → v ∈ answers r → _yields_ {τ} e v
    once    : {v : Val τ} (m m′ : v ∈ answers r) → founded m ≡ founded m′ → m ≡ m′
    -- After an exhausted run nothing is missing, and the listing is the same reader.
    all     : Exhausted (status r) → {v : Val τ} → v ∈ answers r ≅ _yields_ {τ} e v
    agrees  : (x : Exhausted (status r)) {v : Val τ} (m : v ∈ answers r) → to (all x) m ≡ founded m
open Answers public

module _ {τ : Ty} {e : Exp ∅ τ} where

  ----------------------------------------------------------------------
  -- One provider

  module _ {r : Outcome (Val τ)} (a : Answers {τ} e r) where

    -- The position of a derivation. The reader sends it back to that derivation.
    position : Exhausted (status r) → {v : Val τ} → _yields_ {τ} e v → v ∈ answers r
    position x = from (all a x)

    position-founded : (x : Exhausted (status r)) {v : Val τ} (d : _yields_ {τ} e v) → founded a (position x d) ≡ d
    position-founded x d = trans (sym (agrees a x (position x d))) (to-from (all a x) d)

    -- For a FIXED reader the position is determined: whatever lookup a second bijection
    -- offers, if its forward map is this reader, it gives the same position.
    one-lookup : (x : Exhausted (status r)) (f : {v : Val τ} → v ∈ answers r ≅ _yields_ {τ} e v)
               → ({v : Val τ} (m : v ∈ answers r) → to f m ≡ founded a m)
               → {v : Val τ} (d : _yields_ {τ} e v) → from f d ≡ position x d
    one-lookup x f same d = once a (from f d) (position x d)
      (trans (sym (same (from f d))) (trans (to-from f d) (sym (position-founded x d))))

    -- A value that an exhausted run doesn't list has no source derivation.
    absent : Exhausted (status r) → (v : Val τ) → (v ∈ answers r → ⊥) → _yields_ {τ} e v → ⊥
    absent x v n d = n (position x d)

  -- The same for two certificates of one outcome whose readers agree.
  same-reader : {r : Outcome (Val τ)} (a b : Answers {τ} e r)
              → ({v : Val τ} (m : v ∈ answers r) → founded a m ≡ founded b m)
              → (x y : Exhausted (status r)) {v : Val τ} (d : _yields_ {τ} e v) → position a x d ≡ position b y d
  same-reader a b same x y d = once b (position a x d) (position b y d)
    (trans (sym (same (position a x d))) (trans (position-founded a x d) (sym (position-founded b y d))))

  ----------------------------------------------------------------------
  -- Two providers of one source program

  module _ {r s : Outcome (Val τ)} (a : Answers {τ} e r) (b : Answers {τ} e s) where

    -- Whatever `r` returned, also cut, is part of a finished `s`: each position goes to
    -- one with the same source derivation, and two positions stay apart.
    part-of : Exhausted (status s) → {v : Val τ} → v ∈ answers r → v ∈ answers s
    part-of y m = position b y (founded a m)

    part-of-founded : (y : Exhausted (status s)) {v : Val τ} (m : v ∈ answers r) → founded b (part-of y m) ≡ founded a m
    part-of-founded y m = position-founded b y (founded a m)

    part-of-once : (y : Exhausted (status s)) {v : Val τ} (m m′ : v ∈ answers r) → part-of y m ≡ part-of y m′ → m ≡ m′
    part-of-once y m m′ p = once a m m′
      (trans (sym (part-of-founded y m)) (trans (cong (founded b) p) (part-of-founded y m′)))

  -- Two finished providers list the same bag: for each value, its positions correspond
  -- one to one, and corresponding positions have the same source derivation.
  one-bag : {r s : Outcome (Val τ)} (a : Answers {τ} e r) (b : Answers {τ} e s)
          → Exhausted (status r) → Exhausted (status s) → (v : Val τ) → v ∈ answers r ≅ v ∈ answers s
  one-bag a b x y v = iso (part-of a b y) (part-of b a x) (back a b x y) (back b a y x)
    where
    back : {r s : Outcome (Val τ)} (a : Answers {τ} e r) (b : Answers {τ} e s) (x : Exhausted (status r)) (y : Exhausted (status s))
         → (m : v ∈ answers r) → part-of b a x (part-of a b y m) ≡ m
    back a b x y m = once a _ m (trans (part-of-founded b a x (part-of a b y m)) (part-of-founded a b y m))
