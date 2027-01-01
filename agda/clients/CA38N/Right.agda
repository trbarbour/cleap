{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38N, the theorems.
--
-- * For any codec and every text the faster decoder gives what CA33I's gives (`same-decoder`): the same value, or nothing in both. So it has one text for
--   each value, and no other (`faster-decoded`, `only-its-text`).
-- * So the readers reply as CA37N's do, for every text, request and what is asked of a place (`same-seen`, `same-strictly`). Which refusal it is, is part of
--   the reply, and so is its priority. They are CA34T's and CA36N's readers too (`as-seen`, `as-strict`).
module CA38N.Right where

open import Agda.Builtin.Nat using (_==_)
open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime using (Decisions)
open import CA22B.Text using (Symbol ; write ; read ; read-back ; both-true ; same-number ; itself)
open import CA32I.Codec using (Codec ; put ; get ; right ; _then_ ; once)
open import CA32I.Saved using (Code ; Here)
open import CA33I.Whole
open import CA34T.Once using (Shared ; format ; encode ; decode ; decoded ; seen) renaming (only-its-text to only-its-shared-text ; spelled to spelled-shared)
open import CA36N.OnePass using (How ; strictly-once)
open import CA37N.Quick using (seen-quickly ; strictly-quickly ; known-quickly ; of-shared-quickly)
open import CA37N.Right using (same-as-seen ; same-as-once)
open import CA38N.Decoder
open import CA38N.Quick
open import CA38N.Spelled

------------------------------------------------------------------------
-- 1. Two lists of numbers

same-lists : (ms ns : List Nat) → same-numbers ms ns ≡ true → ms ≡ ns
same-lists []       []       _ = refl
same-lists []       (_ ∷ _)  ()
same-lists (_ ∷ _)  []       ()
same-lists (m ∷ ms) (n ∷ ns) e = both (same-number m n (fst (both-true e))) (same-lists ms ns (snd (both-true {m == n} e)))
  where
  both : {m n : Nat} {ms ns : List Nat} → m ≡ n → ms ≡ ns → m ∷ ms ≡ n ∷ ns
  both refl refl = refl

list-itself : (ns : List Nat) → same-numbers ns ns ≡ true
list-itself []       = refl
list-itself (n ∷ ns) = trans (cong (_&& same-numbers ns ns) (itself n)) (list-itself ns)

-- Two readers that take for each value its one text, and no other. They can't differ.
one-reader : {X : Set} (text-of : X → List Symbol) (D E : List Symbol → Maybe X) →
             ((x : X) → D (text-of x) ≡ just x) → ((x : X) (text : List Symbol) → D text ≡ just x → text ≡ text-of x) →
             ((x : X) → E (text-of x) ≡ just x) → ((x : X) (text : List Symbol) → E text ≡ just x → text ≡ text-of x) → (text : List Symbol) → D text ≡ E text
one-reader text-of D E d d-only e e-only text = by (D text) (E text) refl refl
  where
  by : (a b : Maybe _) → D text ≡ a → E text ≡ b → a ≡ b
  by nothing  nothing  _ _ = refl
  by (just x) b        p q = trans (sym (trans (cong E (d-only x text p)) (e x))) q
  by nothing  (just y) p q = trans (sym p) (trans (cong D (e-only y text q)) (d y))

------------------------------------------------------------------------
-- 2. Any codec

module Any {X : Set} (format : Codec X) where
  open Faster format
  module Before = Whole format

  -- What is written is read.
  faster-decoded : (x : X) → decode-faster (Before.encode x) ≡ just x
  faster-decoded x = trans (cong (from-numbers text) (read-back ns)) (trans (cong (_then only text ns) (right format x []))
      (cong (if-so x) (trans (cong (_&& same-numbers ns ns) (spelled-right ns)) (list-itself ns))))
    where
    ns   = put format x []
    text = write ns

  only-its-text : (x : X) (text : List Symbol) → decode-faster text ≡ just x → text ≡ Before.encode x
  only-its-text x text = from (get format ns)
    where
    ns = read text
    if-both : (y : X) (b : Bool) → (well-spelled text && same-numbers (put format y []) ns) ≡ b → if-so y b ≡ just x → text ≡ Before.encode x
    if-both y true  h e = trans (sym (only-spelling text (fst (both-true h))))
      (cong write (trans (sym (same-lists (put format y []) ns (snd (both-true {well-spelled text} h)))) (cong (λ y → put format y []) (once e))))
    if-both y false h ()
    from : (m : Maybe (X × List Nat)) → (m then only text ns) ≡ just x → text ≡ Before.encode x
    from (just (y , []))    e = if-both y _ refl e
    from (just (_ , _ ∷ _)) ()
    from nothing            ()

  same-decoder : (text : List Symbol) → decode-faster text ≡ Before.decode text
  same-decoder = one-reader Before.encode decode-faster Before.decode faster-decoded only-its-text Before.decoded Before.only-its-text

------------------------------------------------------------------------
-- 3. CA34T's shared texts, and the readers

private
  module Here′ = Any format

same-shared : (text : List Symbol) → decode-shared text ≡ decode text
same-shared = one-reader encode decode-shared decode
  (λ s → trans (is-faster (encode s)) (trans (cong (Faster.decode-faster format) (spelled-shared s)) (Here′.faster-decoded s)))
  (λ s text e → trans (Here′.only-its-text s text (trans (sym (is-faster text)) e)) (sym (spelled-shared s)))
  decoded only-its-shared-text

module _ (c : Code) (f : Nat) (δ : Decisions) {B : Set} (g : Maybe (Here c f δ) → B) where

  same-seen : (text : List Symbol) → seen-faster c f δ g text ≡ seen-quickly c f δ g text
  same-seen text = cong (known-quickly c f δ g) (same-shared text)

  as-seen : (text : List Symbol) → seen-faster c f δ g text ≡ seen c f δ g text
  as-seen text = trans (same-seen text) (same-as-seen c f δ g text)

  module _ (how : How) where

    same-strictly : (text : List Symbol) → strictly-faster c f δ g how text ≡ strictly-quickly c f δ g how text
    same-strictly text = cong (of-shared-quickly c f δ g how) (same-shared text)

    as-strict : (text : List Symbol) → strictly-faster c f δ g how text ≡ strictly-once how c f δ g text
    as-strict text = trans (same-strictly text) (same-as-once c f δ g how text)
