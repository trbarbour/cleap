{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32R, the theorems.
--
-- * For every choice of earlier members, every way to see that pairs are apart, all rounds and any
--   parts, the number is between the best limits.
-- * With the same pairs proved apart and the same solves this client is never behind CA31R's. With
--   no such pair that is CA31R's client as it is.
-- * A pair that was proved to be apart is never paid for.

module CA32R.Right where

open import Kics.Base
open import Kics.Bag using (Discrete ; sym ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; smaller-greatest)
open import CA13H.Language using (Val ; _⇔_)
open import CA15C.Finite using (size ; val-discrete)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA28P.Lists using (Listing)
open import CA29D.Exact using () renaming (module General to Pairs)
open import CA29D.Forest using (Family)
import CA29D.OfBlocks as D
open import CA30E.Grow using (each)
open import CA30R.Ledger
open import CA30R.Right using (module Enclosed)
open import CA30R.Spend using (Question ; module Solve)
open import CA31D.Right using () renaming (module Tight to Two)
open import CA31E.Once using (NoneLike ; not-again)
open import CA31E.Resume using (unasked)
open import CA31E.Splits using (sum ; _⊒_)
open import CA31P.Hints using (Hints)
open import CA31R.Client
open import CA31R.Splits
open import CA31R.Tight using (Step ; bounds ; asked-in ; one-each ; module Tight ; module Opened)
open import CA32D.Many using (Choice)
open import CA32D.Right using (no-higher ; module Upper)
open import CA32E.Apart using (Way)
open import CA32E.Ready using (with-zeros)
open import CA32E.Right using (pairs-of ; Empty ; AllHave ; all-still ; zeros-known ; zeros ; zeros-empty) renaming (module Around to Zero)
open import CA32R.Behind
open import CA32R.Combined

private variable
  j n : Nat

private
  larger-least : (a b z : Nat) → a ≤ z → b ≤ z → larger a b ≤ z
  larger-least a b z p q = by (a ≤ᵇ b)
    where
    by : (d : Bool) → choose d b a ≤ z
    by true  = q
    by false = p

------------------------------------------------------------------------
-- 1. Side by side with CA31R's client, which starts from the same ledger

module _ (which : Choice n) (ns : Family Nat n) where

  closer : (t : Ledger n) → bounds ns t ⊒ many-bounds which ns t
  closer t = ≤-refl (lowest (bounds ns t)) , no-higher which t ns (planned t)

  same-questions : (t : Ledger n) → (one-then-many which ns t ≡ one-each ns t) ⊎ (one-each ns t ≡ [])
  same-questions t = by (one-each ns t)
    where
    by : (qs : List (Question n)) → (or-else which ns qs (for-many which ns t) ≡ qs) ⊎ (qs ≡ [])
    by []       = inr refl
    by (q ∷ qs) = inl refl

------------------------------------------------------------------------
-- 2. No solve is paid for a pair that is apart, in either order of its members.

NoneOf : List (Question n) → List (Question n) → Set
NoneOf ps []       = ⊤
NoneOf ps (q ∷ qs) = NoneLike q ps × NoneOf ps qs

module _ (which : Choice n) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (steps : List Step) (period : Maybe Nat) where
  private
    module C = Combined which meet number xs ns steps period
    open Solve meet number xs ns using (solved)
    M = many-bounds which ns
    E = one-then-many which ns

  paid : Nat → C.Client → List (Question n)
  paid = bill (unasked ns) M (asked-in ns) E period solved

  private
    none-like : (t : Ledger n) (q : Question n) (ps : List (Question n)) → unasked ns t q ≡ true → AllHave meet number xs ns t ps → NoneLike q ps
    none-like t q []       u h        = tt
    none-like t q (p ∷ ps) u (h , hs) = not-again meet number xs ns t q p u h , none-like t q ps u hs

    never : (a : Nat) (c : C.Client) (ps : List (Question n)) → AllHave meet number xs ns (C.ledger-of c) ps → NoneOf ps (paid a c)
    never a       (C.done _ _)                   ps h = tt
    never zero    (C.waiting _ _ _ _ _ _ _ _)    ps h = tt
    never (suc a) (C.waiting t k d q qs rs u o)  ps h = none-like t q ps o h
      , never a (C.onward rs qs (solved t q) k d u) ps (subst (λ t → AllHave meet number xs ns t ps)
          (sym (onward-ledger (unasked ns) M (asked-in ns) E period solved rs qs (solved t q) k d u)) (all-still meet number xs ns t q ps h))

  zeros-never-paid : (zs : Hints n) → Empty meet number xs ns zs → (a : Nat) → NoneOf (pairs-of zs) (paid a (C.start zs))
  zeros-never-paid zs e a = never a (C.start zs) (pairs-of zs)
    (subst (λ t → AllHave meet number xs ns t (pairs-of zs)) (sym (Keeps.next-keeps (unasked ns) M (asked-in ns) E period (λ t _ → t ≡ t₀) (λ _ _ p → p) steps t₀ (M t₀) refl))
      (zeros-known meet number xs ns zs (fresh ns) e))
    where
    t₀ = with-zeros zs (fresh ns)

------------------------------------------------------------------------
-- 3. Around the number, for any members that each show finitely many things

module Around {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
              (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
              (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Two d Shows listed meet meet-exact number number-right using (Sound ; solved-sound ; two-enclosed)
  open Pairs d Shows listed meet meet-exact number number-right using (Some)
  open Enclosed d Shows listed meet meet-exact number number-right using (limits-meet)
  open Upper d Shows listed meet meet-exact number number-right using (many-enclosed)
  open Zero d Shows listed meet meet-exact number number-right using (zeros-sound)

  Inside : Limits → Nat → Set
  Inside k u = (lowest k ≤ u) × (u ≤ highest k)

  module _ {n : Nat} (xs : Family X n) (us : List A) (U : Listing d (Some xs) us) (zs : Hints n) (e : Empty meet number xs (each number xs) zs)
           (steps : List Step) (period : Maybe Nat) where
    private
      N  = each number xs
      t₀ = with-zeros zs (fresh N)
      s₀ = zeros-sound xs zs e

      -- Any limits that enclose the number for a sound ledger, and any last source of questions
      module _ (read : Ledger n → Limits) (encloses : (t : Ledger n) → Sound xs t → Inside (read t) (size us)) (last : Ledger n → List (Question n)) where
        open Clients Step (unasked N)
        open Between read (asked-in N) last period
        open Given (Solve.solved meet number xs N)

        inside-after : (a : Nat) → Inside (best (fst (resume a (opened steps t₀)))) (size us)
        inside-after a = snd (resume-keeps (Solve.solved meet number xs N) (λ t k q _ (h , i) → solved-sound xs t q h , i) a (opened steps t₀)
          (next-keeps steps t₀ (read t₀) (s₀ , encloses t₀ s₀)))
          where
          checked : (t : Ledger n) (k : Limits) → Sound xs t × Inside k (size us) → Sound xs t × Inside (narrower k (read t)) (size us)
          checked t k (h , l , m) = h , larger-least (lowest k) (lowest (read t)) (size us) l (fst i) , smaller-greatest (highest k) (highest (read t)) (size us) m (snd i)
            where
            i = encloses t h
          open Keeps (unasked N) read (asked-in N) last period (λ t k → Sound xs t × Inside k (size us)) checked

      -- CA31R's client from the same ledger
      module T = Tight meet number xs N steps period

    CA31R-after : List Nat → Limits
    CA31R-after as = T.best (fst (T.add-all as (T.next steps t₀ (bounds N t₀) , 0)))

    module _ (which : Choice n) where
      private
        module C = Combined which meet number xs N steps period

        total : (as : List Nat) → C.add-all as (C.start zs , 0) ≡ C.resume (sum as) (C.start zs)
        total as = parts-don't-matter (unasked N) (many-bounds which N) (asked-in N) (one-then-many which N) period (Solve.solved meet number xs N) as (C.start zs)

        many-inside : (a : Nat) → Inside (C.best (fst (C.resume a (C.start zs)))) (size us)
        many-inside = inside-after (many-bounds which N) (λ t h → many-enclosed xs which t h (planned t) us U) (one-then-many which N)

      limits-after : List Nat → Limits
      limits-after as = C.best (fst (C.add-all as (C.start zs , 0)))

      around : (as : List Nat) → Inside (limits-after as) (size us)
      around as = subst (λ w → Inside (C.best (fst w)) (size us)) (sym (total as)) (many-inside (sum as))

      known-number : (as : List Nat) → highest (limits-after as) ≤ lowest (limits-after as) → size us ≡ highest (limits-after as)
      known-number as = limits-meet xs (limits-after as) us (around as)

      -- After the same parts
      not-behind : (as : List Nat) → CA31R-after as ⊒ limits-after as
      not-behind as = subst (λ w → T.best (fst w) ⊒ limits-after as)
        (sym (parts-don't-matter (unasked N) (bounds N) (asked-in N) (one-each N) period (Solve.solved meet number xs N) as (T.next steps t₀ (bounds N t₀))))
        (subst (λ w → T.best (fst (T.resume (sum as) (T.next steps t₀ (bounds N t₀)))) ⊒ C.best (fst w)) (sym (total as))
          (never-behind (unasked N) (asked-in N) period (bounds N) (many-bounds which N) (closer which N) (one-each N) (one-then-many which N) (same-questions which N)
            (Solve.solved meet number xs N) steps t₀ (sum as) (size us)
            (inside-after (bounds N) (λ t h → two-enclosed xs t h (planned t) us U) (one-each N) (sum as)) (many-inside (sum as))))

------------------------------------------------------------------------
-- 4. CA27F's blocks

module _ (which : Choice n) (way : Way j) (as : Family (Block j) n) (tried : Hints n) (steps : List Step) (period : Maybe Nat) where
  private
    module A = Around (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right
    zs = zeros way as tried
    e  = zeros-empty way as tried

  never-paid : (a : Nat) → NoneOf (pairs-of zs) (paid which joint tuples as (each tuples as) steps period a (Combined.start which joint tuples as (each tuples as) steps period zs))
  never-paid = zeros-never-paid which joint tuples as (each tuples as) steps period zs e

  module _ (us : List (Val j)) (U : Lists (D.Some as) us) (parts : List Nat) where
    private
      k = after-parts which way tried steps period parts as

    union-around : (lowest k ≤ size us) × (size us ≤ highest k)
    union-around = A.around as us U zs e steps period which parts

    union-known : highest k ≤ lowest k → size us ≡ highest k
    union-known = A.known-number as us U zs e steps period which parts

    -- Never behind CA31R's client that starts with the same zeros
    within-CA31R : A.CA31R-after as us U zs e steps period parts ⊒ k
    within-CA31R = A.not-behind as us U zs e steps period which parts

-- Without a pair to try, that is CA31R's client as it is.
within-CA31R-itself : (which : Choice n) (way : Way j) (as : Family (Block j) n) (us : List (Val j)) → Lists (D.Some as) us → (steps : List Step) (period : Maybe Nat) (parts : List Nat) →
                      Opened.after-parts joint tuples steps period parts as ⊒ after-parts which way [] steps period parts as
within-CA31R-itself which way as us U steps period = within-CA31R which way as [] steps period us U
