{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34K, the theorems for CA33R's client. A question is paid at most once, in any order of its members,
-- whatever the classes are, and however the certificate goes on: while it waits, when it has its number,
-- and when it is refused. A question of the certificate, of a round and of the tail count as the same one if
-- they name the same members. A pair that was known to be empty is never paid.
module CA34K.Right where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import CA13D.Arithmetic using (choose)
open import CA13H.Language using (Var)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger
open import CA30R.Spend using (Question ; pair ; triple ; module Solve)
open import CA31E.Once using (Has ; has-now ; has-still ; not-again)
open import CA31E.Resume using (answered ; is-third ; _or_)
open import CA31P.Hints using (Hints)
open import CA31R.Client
open import CA31R.Splits
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA32E.Apart using (Way)
open import CA32E.Ready using (module Zeros ; with-zeros)
open import CA32E.Right using (Empty ; AllHave ; pairs-of ; zeros-known)
open import CA33D.Classes using (Class)
open import CA33F.Tail
open import CA33R.Certificate
open import CA34K.Key
open import CA34K.Once

private variable
  j n : Nat

------------------------------------------------------------------------
-- 1. What the ledger says of a triple depends on its key only.

private
  or-swap : (a b c : Bool) → (a or (b or c)) ≡ (b or (a or c))
  or-swap true  true  c = refl
  or-swap true  false c = refl
  or-swap false true  c = refl
  or-swap false false c = refl

  or-ends : (a b : Bool) → (a or b) ≡ (b or a)
  or-ends true  true  = refl
  or-ends true  false = refl
  or-ends false true  = refl
  or-ends false false = refl

  or-first : (b c : Bool) → b ≡ true → (b or c) ≡ true
  or-first b c e = cong (λ b → choose b true c) e

  both-true : (a b : Bool) → choose a (choose b false true) false ≡ true → b ≡ false
  both-true true  true  ()
  both-true true  false _ = refl
  both-true false b     ()

  differ : true ≡ false → ⊥
  differ ()

  to-false : (b : Bool) → (b ≡ true → ⊥) → b ≡ false
  to-false true  n = ⊥-elim (n refl)
  to-false false _ = refl

module _ (t : Ledger n) where
  private
    s : (a b c : Var n) → Bool
    s a b c = is-third a (thirds (look t b c))

    stored : (a b c : Var n) → Bool
    stored a b c = answered t (triple a b c)

    first-two : (a b c : Var n) → stored b a c ≡ stored a b c
    first-two a b c = order (s b a c) (s b c a) (s a b c) (s a c b) (s c b a) (s c a b)
      where
      -- With the six in the order of (b, a, c), and in that of (a, b, c)
      order : (x₁ x₂ x₃ x₄ x₅ x₆ : Bool) → (x₁ or (x₂ or (x₃ or (x₄ or (x₅ or x₆))))) ≡ (x₃ or (x₄ or (x₁ or (x₂ or (x₆ or x₅)))))
      order x₁ x₂ x₃ x₄ x₅ x₆ =
        trans (cong (x₁ or_) (trans (or-swap x₂ x₃ _) (cong (x₃ or_) (or-swap x₂ x₄ _)))) (trans (or-swap x₁ x₃ _) (cong (x₃ or_) (trans (or-swap x₁ x₄ _)
          (cong (x₄ or_) (cong (x₁ or_) (cong (x₂ or_) (or-ends x₅ x₆)))))))

    last-two : (a b c : Var n) → stored a c b ≡ stored a b c
    last-two a b c = order (s a c b) (s a b c) (s c a b) (s c b a) (s b a c) (s b c a)
      where
      order : (x₁ x₂ x₃ x₄ x₅ x₆ : Bool) → (x₁ or (x₂ or (x₃ or (x₄ or (x₅ or x₆))))) ≡ (x₂ or (x₁ or (x₅ or (x₆ or (x₃ or x₄)))))
      order x₁ x₂ x₃ x₄ x₅ x₆ = trans (or-swap x₁ x₂ _) (cong (x₂ or_) (cong (x₁ or_)
        (trans (cong (x₃ or_) (or-swap x₄ x₅ x₆)) (trans (or-swap x₃ x₅ _) (cong (x₅ or_) (trans (cong (x₃ or_) (or-ends x₄ x₆)) (or-swap x₃ x₆ x₄)))))))

  stored-by-key : (a b c a′ b′ c′ : Var n) → key (triple a b c) ≡ key (triple a′ b′ c′) → answered t (triple a b c) ≡ answered t (triple a′ b′ c′)
  stored-by-key = by-key₃ stored first-two last-two

------------------------------------------------------------------------
-- 2. The law for CA33F's client, for any members and numbers

-- Two questions with the same members, wherever they come from
SameKey : Asked n → Asked n → Set
SameKey q p = key (question q) ≡ key (question p)

module _ {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) where
  open Answer meet number xs ns using (learn)
  open Solve meet number xs ns using (solved)

  private
    learns : (t : Known n) (q : Asked n) → ledger (learn t q) ≡ solved (ledger t) (question q)
    learns t (plain _)          = refl
    learns t (wanted _ _ _ _ _) = refl

    -- A triple with a key that has its answer
    clash : (l : Ledger n) (a b c : Var n) (r : Question n) → Has l r → key (triple a b c) ≡ key r → answered l (triple a b c) ≡ false → ⊥
    clash l a b c r@(pair _ _)          h e f = same-key-alike (triple a b c) r e
    clash l a b c r@(triple a′ b′ c′) h e f =
      differ (trans (sym (or-first (is-third a′ (thirds (look l b′ c′))) _ h)) (trans (sym (stored-by-key l a b c a′ b′ c′ e)) f))

    turned-down : (t : Known n) (q p : Asked n) → Has (ledger t) (question p) → SameKey q p → worth ns t q ≡ false
    turned-down t q@(plain r)          p h e = to-false (worth ns t q) λ w → not-again meet number xs ns (ledger t) r (question p) w h (same-key-alike r (question p) e)
    turned-down t q@(wanted r _ a b c) p h e = to-false (worth ns t q) λ w → clash (ledger t) a b c (question p) h e
      (both-true (still-wanted (beyond t) (asked t) r) (answered (ledger t) (triple a b c)) w)

  -- The sign of a solved pair is that its two cells are exact, and that of a triple that it is stored.
  the-law : Law (worth ns) learn SameKey
  the-law = record
    { Settled = λ t p → Has (ledger t) (question p)
    ; settles = λ t q → subst (λ l → Has l (question q)) (sym (learns t q)) (has-now meet number xs ns (ledger t) (question q))
    ; still   = λ t q p h → subst (λ l → Has l (question p)) (sym (learns t q)) (has-still meet number xs ns (ledger t) (question q) (question p) h)
    ; closed  = turned-down }

  ----------------------------------------------------------------------
  -- 3. CA33R's client

  module _ (which : Choice n) (group : Nat) (steps : List Step) (period : Maybe Nat) (cs : Family Class n) where
    private
      module C = Stopping which group meet number xs ns steps period cs
      module W = WithLaw C.ask-with C.bounds-with C.questions-with C.last-with period C.solve-with
                   (with-certificate (worth ns) (bounds-of which group ns) (in-round which group ns) (one-then-tail which group ns) period learn (λ t → up-to-date ns (ledger t)) number-of asks-for the-law)

    -- What the client pays with these parts, in the order in which it pays
    pays : Hints n → List Nat → List (Asked n)
    pays zs as = charged C.ask-with C.bounds-with C.questions-with C.last-with period C.solve-with as (C.start zs , 0)

    -- No two of these questions have the same members.
    no-repeat : (zs : Hints n) (as : List Nat) → Different SameKey (pays zs as)
    no-repeat zs as = W.charged-once as (C.start zs)

    -- From any client on, in the middle of a round or after a refusal. It need not come from `start`.
    no-repeat-from : (c : C.Client) (as : List Nat) → Different SameKey (charged C.ask-with C.bounds-with C.questions-with C.last-with period C.solve-with as (c , 0))
    no-repeat-from c as = W.charged-once as c

    -- What was paid is no more worth a solve, whether a round, the tail or the certificate asks for it.
    not-chargeable : (c : C.Client) (a : Nat) →
                     Each (λ p → (q : Asked n) → SameKey q p → C.ask-with (C.ledger-of (fst (C.resume a c))) q ≡ false)
                          (paid C.ask-with C.bounds-with C.questions-with C.last-with period C.solve-with a c)
    not-chargeable c a = W.not-worth a c

    -- What has its answer in the ledger isn't paid, also if nobody paid for it before.
    answer-not-paid : (c : C.Client) (as : List Nat) (p : Question n) → Has (C.ledger-now c) p →
                      Each (λ q → key (question q) ≡ key p → ⊥) (charged C.ask-with C.bounds-with C.questions-with C.last-with period C.solve-with as (c , 0))
    answer-not-paid c as p h = W.never-charged as c (plain p) h

    -- Such answers are the pairs that were known to be empty when the client was opened.
    zeros-not-paid : (zs : Hints n) → Empty meet number xs ns zs → (as : List Nat) → Each (λ p → Each (λ q → key (question q) ≡ key p → ⊥) (pays zs as)) (pairs-of zs)
    zeros-not-paid zs e as = all (pairs-of zs) (subst (λ s → AllHave meet number xs ns (ledger (fst s)) (pairs-of zs)) (sym opened-with) (zeros-known meet number xs ns zs (fresh ns) e))
      where
      t₀ = known (with-zeros zs (fresh ns)) 0 0
      opened-with : C.ledger-of (C.start zs) ≡ (t₀ , certificate ns (ledger t₀) cs)
      opened-with = Keeps.next-keeps C.ask-with C.bounds-with C.questions-with C.last-with period (λ s _ → s ≡ (t₀ , certificate ns (ledger t₀) cs)) (λ _ _ p → p)
                      steps (t₀ , certificate ns (ledger t₀) cs) (C.bounds-with (t₀ , certificate ns (ledger t₀) cs)) refl
      all : (ps : List (Question n)) → AllHave meet number xs ns (C.ledger-now (C.start zs)) ps → Each (λ p → Each (λ q → key (question q) ≡ key p → ⊥) (pays zs as)) ps
      all []       _        = tt
      all (p ∷ ps) (h , hs) = answer-not-paid (C.start zs) as p h , all ps hs

------------------------------------------------------------------------
-- 4. CA27F's blocks, with the pairs that a test proves to be apart

module _ (which : Choice n) (group : Nat) (way : Way j) (as : Family (Block j) n) (tried : Hints n) (steps : List Step) (period : Maybe Nat) (cs : Family Class n) (parts : List Nat) where

  blocks-pay : List (Asked n)
  blocks-pay = pays joint tuples as (each tuples as) which group steps period cs (Zeros.proved way as tried) parts

  blocks-pay-once : Different SameKey blocks-pay
  blocks-pay-once = no-repeat joint tuples as (each tuples as) which group steps period cs (Zeros.proved way as tried) parts
